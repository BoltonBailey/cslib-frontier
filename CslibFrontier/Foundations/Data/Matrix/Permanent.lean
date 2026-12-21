/-
Copyright (c) 2026 Samuel Schlesinger, Edward Lockhart, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Edward Lockhart, Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, next to `LinearAlgebra/Matrix/Permanent`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
public import CslibFrontier.Foundations.Data.Matrix.Permanent.Split
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.Matrix.Permanent
import CslibFrontier.Foundations.Algebra.FiniteMagnitude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-!
# Laplace expansion of the permanent

Mathlib proves cofactor expansion of the determinant along the first row and column
(`Matrix.det_succ_row_zero`, `Matrix.det_succ_column_zero`). This file proves the analogous
expansions of the permanent, without signs: for an `(n + 1) × (n + 1)` matrix `A`,
`A.permanent = ∑ j, A 0 j * (A.submatrix Fin.succ j.succAbove).permanent`.

Provides an entrywise Lipschitz perturbation bound for matrix permanents on the hypercube
`[-1, 1]^{α × α}` over a strictly ordered commutative ring.

The permanent of a matrix `A : Matrix n n ℕ` whose entries are all at most `1` is the number of
permutations `σ` with `A i (σ i) = 1` for every `i`, that is, the number of perfect matchings of
the bipartite graph whose edges are the one-entries of `A`.

Boolean permutation matrices supported in an arbitrary relation are counted by the permutations
respecting that relation (`Matrix.card_filter_isPermMatrix`).

`Matrix.permanent_succ_row` and `Cslib.ForMathlib.Matrix.permanent_succ_column` expand the
permanent of an `(n + 1) × (n + 1)` matrix along an arbitrary row or column, generalizing the
expansions along row and column `0` above. As a consequence, the
permanent is affine in each single entry (`Matrix.permanent_add_single`).

Read a square matrix `M` as the weighted adjacency matrix of a digraph, so that its permanent is
the total weight of its cycle covers. A *relay vertex* is a vertex with a self-loop of weight `1`,
one incoming edge `s → z` of weight `a` and one outgoing edge `z → t` of weight `b`. A cycle
cover either uses the self-loop at `z`, or passes `s → z → t`. Removing `z` and adding `a * b` to
the weight of `s → t` therefore preserves the permanent (`Matrix.permanent_eq_of_relay`). This is
the local replacement behind the reduction from nonnegative integer matrices to 0/1 matrices
[Valiant][Valiant1979], [Goldreich, proof of Proposition 6.22][Goldreich2007Draft].

If `2 * half = 1`, adding the permanents obtained by setting one entry to `0` and `1` gives
twice the permanent with that entry set to `half`. This is the permanent calculation in
[Orzel et al., Claim 13, p. 47:10][OrzelSrinivasanTavenasYehudayoff2025]. The identity is an
immediate consequence of row additivity and homogeneity, over any commutative semiring with
the displayed half-of-two hypothesis.

Read a square matrix as the weighted adjacency matrix of a digraph, so that its permanent is the
total weight of its cycle covers. Reductions to the permanent, such as Valiant's
[Valiant][Valiant1979], replace parts of a digraph by small weighted digraphs, *gadgets*, which
the rest of the digraph enters only at *entry* vertices and leaves only at *exit* vertices.

Here the gadget sits on the vertices `g a` for an embedding `g : W ↪ V`. Its entries and exits are
given by embeddings `entry : P ↪ W` and `exit : Q ↪ W` of port types `P` and `Q`. The matrix is
`A + D`, where `A` is supported on the gadget block and `D` meets the gadget only in exit rows and
entry columns. `permOn_add_of_gadget` sums over the set `Out` of exits through which a cycle cover
leaves the gadget and the set `In` of entries through which it comes back. Each term is the minor
of the gadget without the rows of `Out` and the columns of `In`, times the permanent sum of `D` in
which the gadget is replaced by those exits (as rows) and entries (as columns). Once the minors
of a gadget are known, this removes the gadget from the analysis.

The minors of a placed gadget are read off in the gadget's own indices by
`permOn_map_sdiff_eq_permOnList`, which evaluates them as `permOnList` on explicit lists.

## Main results

* `Matrix.permanent_succ_column_zero`: Laplace expansion of the permanent along column 0.
* `Matrix.permanent_succ_row_zero`: Laplace expansion of the permanent along row 0.
* `Matrix.abs_permanent_sub_le`: if `A, B : Matrix α α R` satisfy `|A i j| ≤ 1`, `|B i j| ≤ 1`,
  and `|A i j - B i j| ≤ ε` for all `i, j`, then
  `|A.permanent - B.permanent| ≤ (Fintype.card α)! · (Fintype.card α) · ε`.
* `Matrix.permanent_eq_card_filter_of_le_one`: the permanent of a 0/1 matrix counts permutations.
* `Matrix.card_filter_isPermMatrix`: Boolean permutation matrices supported in a relation are as
  many as the permutations along it.
* `Matrix.permanent_ne_zero_iff_of_nonneg`: a matrix with nonnegative entries has a nonzero
  permanent exactly when some permutation runs along nonzero entries, that is, when the bipartite
  graph of its support has a perfect matching.
* `Matrix.permanent_succ_row`, `Cslib.ForMathlib.Matrix.permanent_succ_column`: Laplace expansions.
* `Matrix.permanent_add_single`: adding `c` to entry `(s, t)` adds `c` times its minor.
* `Matrix.permanent_eq_of_relay`: removing a relay vertex.
* `Matrix.permanent_updateRow_update_zero_add_one`: eliminate a selector in one entry.
* `Matrix.permOn_add_of_gadget`: elimination of a placed gadget.
* `Matrix.permOn_map_sdiff_eq_permOnList`: a minor of a placed gadget, in the gadget's indices.

## References

* [L. Valiant, *The complexity of computing the permanent*][Valiant1979]
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, 2007 draft]
  [Goldreich2007Draft]
* [I. Orzel et al.][OrzelSrinivasanTavenasYehudayoff2025], *The Algebraic Cost of a Boolean Sum*,
  §3.3, Claim 13
-/

public section

open Cslib.ForMathlib.Finset (abs_prod_le_one abs_sum_le_card_mul)

namespace Matrix

open Equiv Finset Fintype

variable {R : Type*} [CommSemiring R]

/-- **Laplace expansion of the permanent along column 0.** -/
theorem permanent_succ_column_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.permanent = ∑ i : Fin (n + 1), A i 0 * (A.submatrix i.succAbove Fin.succ).permanent := by
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product, Matrix.submatrix]
  refine Finset.sum_congr rfl fun i _ => Fin.cases ?_ (fun i => ?_) i
  · simp [Fin.prod_univ_succ, Matrix.permanent, Finset.mul_sum]
  · rw [← permanent_permute_cols i.cycleRange, Matrix.permanent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Fin.prod_univ_succ, Fin.succAbove_cycleRange]

/-- **Laplace expansion of the permanent along row 0.** -/
theorem permanent_succ_row_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.permanent = ∑ j : Fin (n + 1), A 0 j * (A.submatrix Fin.succ j.succAbove).permanent := by
  rw [← permanent_transpose A, permanent_succ_column_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← permanent_transpose]
  simp only [transpose_apply, transpose_submatrix, transpose_transpose]

end Matrix

namespace Matrix

private theorem abs_prod_sub_prod_le {ι R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : Finset ι) (a b : ι → R) {ε : R}
    (ha : ∀ i ∈ s, |a i| ≤ 1) (hb : ∀ i ∈ s, |b i| ≤ 1) (hd : ∀ i ∈ s, |a i - b i| ≤ ε) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ (s.card : R) * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hmem {i} (hi : i ∈ s) : i ∈ insert x s := Finset.mem_insert_of_mem hi
    have hpa := ih (fun _ hi => ha _ (hmem hi)) (fun _ hi => hb _ (hmem hi))
      (fun _ hi => hd _ (hmem hi))
    have hpb : |∏ i ∈ s, b i| ≤ 1 := abs_prod_le_one s fun _ hi => hb _ (hmem hi)
    have h1 := (abs_mul (a x) _).trans_le <|
      (mul_le_of_le_one_left (abs_nonneg _) (ha x (Finset.mem_insert_self x s))).trans hpa
    have h2 := (abs_mul (a x - b x) _).trans_le <|
      (mul_le_of_le_one_right (abs_nonneg _) hpb).trans (hd x (Finset.mem_insert_self x s))
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    calc |a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i|
        = |a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a x - b x) * ∏ i ∈ s, b i| := by ring_nf
      _ ≤ |a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| + |(a x - b x) * ∏ i ∈ s, b i| := abs_add_le _ _
      _ ≤ (s.card : R) * ε + ε := add_le_add h1 h2
      _ = ((s.card + 1 : ℕ) : R) * ε := by push_cast; ring

/-- Entrywise permanent perturbation bound: if `A, B : Matrix α α R` satisfy `|A i j| ≤ 1`,
`|B i j| ≤ 1`, and `|A i j - B i j| ≤ ε` for all `i, j`, then
`|A.permanent - B.permanent| ≤ (Fintype.card α)! · (Fintype.card α) · ε`. -/
theorem abs_permanent_sub_le {α R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (A B : Matrix α α R) {ε : R}
    (hA : ∀ i j, |A i j| ≤ 1) (hB : ∀ i j, |B i j| ≤ 1) (hd : ∀ i j, |A i j - B i j| ≤ ε) :
    |A.permanent - B.permanent| ≤ ((Fintype.card α).factorial : R) * (Fintype.card α : R) * ε := by
  rw [Matrix.permanent, Matrix.permanent, ← Finset.sum_sub_distrib]
  have hbound := abs_sum_le_card_mul (Finset.univ : Finset (Equiv.Perm α))
    (f := fun σ => ∏ i, A (σ i) i - ∏ i, B (σ i) i) (A := (Fintype.card α : R) * ε)
    fun σ _ => by
      simpa only [Finset.card_univ] using
        abs_prod_sub_prod_le Finset.univ (fun i => A (σ i) i) (fun i => B (σ i) i)
          (fun i _ => hA (σ i) i) (fun i _ => hB (σ i) i) (fun i _ => hd (σ i) i)
  simpa only [Finset.card_univ, Fintype.card_perm, mul_assoc] using hbound

end Matrix

section

open Finset

namespace Matrix

section

variable {n : ℕ}

/-- **Boolean permutation matrices count permutations.** The Boolean `n × n` matrices with a
`true` entry in every row, at most one in every row and column, and `true` entries only where
`r` holds, are as many as the permutations `σ` with `r i (σ i)` for every `i`. -/
theorem card_filter_isPermMatrix (r : Fin n → Fin n → Prop) [∀ i j, Decidable (r i j)] :
    (Finset.univ.filter fun M : Fin n → Fin n → Bool =>
        (∀ i, ∃ j, M i j = true) ∧ (∀ i j k, M i j = true → M i k = true → j = k) ∧
          (∀ i k j, M i j = true → M k j = true → i = k) ∧
            ∀ i j, M i j = true → r i j).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ i, r i (σ i)).card := by
  classical
  symm
  refine Finset.card_bij (fun σ _ i j => decide (σ i = j)) (fun σ hσ => ?_)
    (fun σ _ τ _ h => ?_) (fun M hM => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hσ ⊢
    refine ⟨fun i => ⟨σ i, rfl⟩, fun i j k hj hk => hj ▸ hk, fun i k j hi hk => ?_,
      fun i j h => h ▸ hσ i⟩
    exact σ.injective (hi.trans hk.symm)
  · exact Equiv.ext fun i => by simpa [eq_comm] using congrFun (congrFun h i) (σ i)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
    obtain ⟨hrow, huniq, hcol, hsupp⟩ := hM
    choose f hf using hrow
    have hinj : Function.Injective f := fun i k h => hcol i k (f i) (hf i) (h ▸ hf k)
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    refine ⟨σ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun i => hsupp i (f i) (hf i)
    funext i j
    change decide (f i = j) = M i j
    cases h : M i j
    · exact decide_eq_false fun hfj => by simp [← hfj, hf i] at h
    · exact decide_eq_true (huniq i (f i) j (hf i) h)

end

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The permanent of a 0/1 matrix counts the permutations along its one-entries. -/
theorem permanent_eq_card_filter_of_le_one {A : Matrix n n ℕ} (hA : ∀ i j, A i j ≤ 1) :
    A.permanent = #{σ : Equiv.Perm n | ∀ i, A i (σ i) = 1} := by
  rw [← permanent_transpose, permanent, card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs with h
  · exact prod_eq_one fun i _ => h i
  · obtain ⟨i, hi⟩ := not_forall.1 h
    exact prod_eq_zero (mem_univ i) (by have := hA i (σ i); simp only [transpose_apply]; omega)

/-- **The permanent of a nonnegative matrix is nonzero exactly on its support's matchings.** Over
an ordered semiring without zero divisors, a matrix with nonnegative entries has a nonzero
permanent exactly when some permutation `σ` has `A i (σ i) ≠ 0` for every `i`. -/
theorem permanent_ne_zero_iff_of_nonneg {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] [NoZeroDivisors R] [Nontrivial R] {A : Matrix n n R}
    (hA : ∀ i j, 0 ≤ A i j) : A.permanent ≠ 0 ↔ ∃ σ : Equiv.Perm n, ∀ i, A i (σ i) ≠ 0 := by
  rw [← permanent_transpose, permanent]
  simp only [transpose_apply]
  rw [Ne, sum_eq_zero_iff_of_nonneg fun σ _ => prod_nonneg fun i _ => hA _ _]
  simp [prod_eq_zero_iff]

end Matrix

end

namespace Matrix

open Finset

variable {R : Type*} [CommSemiring R]

/-- The reindexing of `Fin (n + 1)` sending `0` to `s` and `i.succ` to `s.succAbove i`. -/
private def rowFront {n : ℕ} (s : Fin (n + 1)) : Fin (n + 1) ≃ Fin (n + 1) :=
  (finSuccEquiv n).trans (finSuccEquiv' s).symm

private theorem rowFront_zero {n : ℕ} (s : Fin (n + 1)) : rowFront s 0 = s := by
  simp [rowFront, finSuccEquiv_zero, finSuccEquiv'_symm_none]

/-- **Laplace expansion of the permanent along row `s`.** -/
theorem permanent_succ_row {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (s : Fin (n + 1)) :
    A.permanent = ∑ j : Fin (n + 1), A s j * (A.submatrix s.succAbove j.succAbove).permanent := by
  rw [← permanent_submatrix_equiv_equiv (rowFront s) (Equiv.refl _) A,
    permanent_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [submatrix_apply, rowFront_zero, Equiv.refl_apply]
  congr 2

end Matrix

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

variable {R : Type*} [CommSemiring R]

/-- **Laplace expansion of the permanent along column `t`.** -/
theorem permanent_succ_column {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (t : Fin (n + 1)) :
    A.permanent = ∑ i : Fin (n + 1), A i t * (A.submatrix i.succAbove t.succAbove).permanent := by
  rw [← permanent_transpose A, permanent_succ_row _ t]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← permanent_transpose]
  simp only [transpose_apply, transpose_submatrix, transpose_transpose]

end Cslib.ForMathlib.Matrix

namespace Matrix

open Finset

variable {R : Type*} [CommSemiring R]

/-- **The permanent is affine in each entry**: adding `c` to entry `(s, t)` adds `c` times the
`(s, t)` minor. -/
theorem permanent_add_single {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (s t : Fin (n + 1)) (c : R) :
    (X + Matrix.of fun i j => if i = s ∧ j = t then c else 0).permanent =
      X.permanent + c * (X.submatrix s.succAbove t.succAbove).permanent := by
  rw [permanent_succ_row _ s, permanent_succ_row X s]
  have hminor (j : Fin (n + 1)) :
      ((X + Matrix.of fun i j => if i = s ∧ j = t then c else 0).submatrix s.succAbove
        j.succAbove) = X.submatrix s.succAbove j.succAbove := by
    ext i l
    simp [Fin.succAbove_ne]
  simp [hminor, add_mul, Finset.sum_add_distrib, ite_mul]

/-- **Removing a relay vertex.** If the last vertex of `M` has a self-loop of weight `1`, its only
other outgoing edge goes to `t` with weight `b`, and its only other incoming edge comes from `s`
with weight `a`, then deleting it and adding `a * b` to entry `(s, t)` preserves the
permanent. -/
theorem permanent_eq_of_relay {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (s t : Fin (n + 1)) (a b : R) (hll : M (Fin.last _) (Fin.last _) = 1)
    (hrow : ∀ j : Fin (n + 1), M (Fin.last _) j.castSucc = if j = t then b else 0)
    (hcol : ∀ i : Fin (n + 1), M i.castSucc (Fin.last _) = if i = s then a else 0) :
    M.permanent = (M.submatrix Fin.castSucc Fin.castSucc +
      Matrix.of fun i j => if i = s ∧ j = t then a * b else 0).permanent := by
  rw [permanent_add_single, permanent_succ_row M (Fin.last _), Fin.sum_univ_castSucc]
  simp only [hll, hrow, Fin.succAbove_last, one_mul, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [add_comm]
  congr 1
  rw [Cslib.ForMathlib.Matrix.permanent_succ_column _ (Fin.last n)]
  have hlast : (t.castSucc).succAbove (Fin.last n) = Fin.last (n + 1) := by
    rw [Fin.succAbove_of_le_castSucc _ _ (by simpa using Fin.le_last t), Fin.succ_last]
  simp only [submatrix_apply, hlast, hcol, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Fin.succAbove_last]
  rw [← mul_assoc, mul_comm b a]
  congr 2
  ext i j
  simp

end Matrix

namespace Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]

/-- Summing the two Boolean substitutions in one entry equals twice the half-substituted
permanent. The explicit hypothesis is satisfied when `2` is invertible. -/
theorem permanent_updateRow_update_zero_add_one (A : Matrix ι ι R) (i j : ι)
    (half : R) (hhalf : 2 * half = 1) :
    (A.updateRow i (Function.update (A i) j 0)).permanent +
        (A.updateRow i (Function.update (A i) j 1)).permanent =
      2 * (A.updateRow i (Function.update (A i) j half)).permanent := by
  have hrows : Function.update (A i) j 0 + Function.update (A i) j 1 =
      (2 : R) • Function.update (A i) j half := by
    funext k
    by_cases hk : k = j
    · subst k
      simp [hhalf]
    · simp [Function.update_of_ne hk, two_mul]
  rw [← permanent_updateRow_add, hrows, permanent_updateRow_smul]

end Matrix

namespace Matrix

open Finset
open Cslib.ForMathlib.Matrix (permOn permOnList permOnList_map permOn_add permOn_eq_permOnList
  permOn_eq_zero_of_col permOn_eq_zero_of_row)

variable {V W R : Type*} [DecidableEq V] [Fintype W] [CommSemiring R]

private theorem gadget_sdiff_ports {I : Type*} [Fintype I] (g : W ↪ V) (emb : I ↪ W)
    (U' : Finset V) (hU'G : U' ⊆ univ.map g) (hmem : ∀ a, (∀ p, a ≠ emb p) → g a ∈ U') :
    univ.map g \ ((univ.filter fun p => g (emb p) ∉ U').map emb).map g = U' := by
  ext u
  simp only [mem_sdiff, mem_map, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨a, rfl⟩, h⟩
    by_contra hu
    exact hu (hmem a fun p hp => h ⟨emb p, ⟨p, hp ▸ hu, rfl⟩, congrArg g hp.symm⟩)
  · intro hu
    obtain ⟨a, -, rfl⟩ := mem_map.1 (hU'G hu)
    exact ⟨⟨a, rfl⟩, fun ⟨_, ⟨p, hp, rfl⟩, hb⟩ => hp (g.injective hb ▸ hu)⟩

/-- **Elimination of a placed gadget.** Let `A` be supported on the block of the gadget vertices
`g a`, and let `D` vanish in the gadget rows other than the exits and in the gadget columns other
than the entries. If the row and column sets contain the gadget, then the permanent sum of `A + D`
is the sum, over the sets `Out` of exits and `In` of entries, of the minor of `A` without the
rows of `Out` and the columns of `In`, times the permanent sum of `D` in which the gadget is
replaced by the exits of `Out` (rows) and the entries of `In` (columns). -/
theorem permOn_add_of_gadget {P Q : Type*} [Fintype V] [Fintype P] [Fintype Q] (g : W ↪ V)
    (entry : P ↪ W) (exit : Q ↪ W) (A D : Matrix V V R)
    (hArow : ∀ i, (∀ a, i ≠ g a) → ∀ j, A i j = 0)
    (hAcol : ∀ j, (∀ b, j ≠ g b) → ∀ i, A i j = 0)
    (hDrow : ∀ a, (∀ q, a ≠ exit q) → ∀ j, D (g a) j = 0)
    (hDcol : ∀ b, (∀ p, b ≠ entry p) → ∀ i, D i (g b) = 0)
    {S T : Finset V} (hS : univ.map g ⊆ S) (hT : univ.map g ⊆ T) :
    permOn (A + D) S T = ∑ Out : Finset Q, ∑ In : Finset P,
      permOn A (univ.map g \ (Out.map exit).map g) (univ.map g \ (In.map entry).map g) *
        permOn D (S \ univ.map g ∪ (Out.map exit).map g)
          (T \ univ.map g ∪ (In.map entry).map g) := by
  set G := univ.map g
  let φ : Finset Q × Finset P → Finset V × Finset V :=
    fun p => (G \ (p.1.map exit).map g, G \ (p.2.map entry).map g)
  have hXG (X : Finset W) : X.map g ⊆ G := map_subset_map.2 (subset_univ X)
  rw [permOn_add, ← sum_product']
  have hsub : (univ ×ˢ univ).image φ ⊆ S.powerset ×ˢ T.powerset := by
    rintro _ hx
    obtain ⟨p, -, rfl⟩ := mem_image.1 hx
    exact mem_product.2 ⟨mem_powerset.2 (sdiff_subset.trans hS),
      mem_powerset.2 (sdiff_subset.trans hT)⟩
  rw [← sum_subset hsub ?zero]
  case zero =>
    rintro ⟨S', T'⟩ hx hnot
    by_contra hne
    have hA0 := left_ne_zero_of_mul hne
    have hD0 := right_ne_zero_of_mul hne
    have hS'G : S' ⊆ G := fun u hu => by_contra fun huG =>
      hA0 (permOn_eq_zero_of_row hu fun v _ => hArow u (fun a ha =>
        huG (ha ▸ mem_map_of_mem g (mem_univ a))) v)
    have hT'G : T' ⊆ G := fun v hv => by_contra fun hvG =>
      hA0 (permOn_eq_zero_of_col hv fun u _ => hAcol v (fun b hb =>
        hvG (hb ▸ mem_map_of_mem g (mem_univ b))) u)
    have hrow (a : W) (ha : ∀ q, a ≠ exit q) : g a ∈ S' := by_contra fun h =>
      hD0 (permOn_eq_zero_of_row (mem_sdiff.2 ⟨hS (mem_map_of_mem g (mem_univ a)), h⟩)
        fun v _ => hDrow a ha v)
    have hcol (b : W) (hb : ∀ p, b ≠ entry p) : g b ∈ T' := by_contra fun h =>
      hD0 (permOn_eq_zero_of_col (mem_sdiff.2 ⟨hT (mem_map_of_mem g (mem_univ b)), h⟩)
        fun u _ => hDcol b hb u)
    refine hnot (mem_image.2 ⟨(univ.filter fun q => g (exit q) ∉ S',
      univ.filter fun p => g (entry p) ∉ T'), mem_univ _, ?_⟩)
    exact Prod.ext (gadget_sdiff_ports g exit S' hS'G hrow)
      (gadget_sdiff_ports g entry T' hT'G hcol)
  have hφ : Set.InjOn φ ↑(univ ×ˢ univ : Finset (Finset Q × Finset P)) := by
    rintro ⟨O₁, I₁⟩ - ⟨O₂, I₂⟩ - h
    simp only [φ, Prod.mk.injEq] at h
    have key {X Y : Finset W} (he : G \ X.map g = G \ Y.map g) : X = Y := by
      have := congrArg (G \ ·) he
      rwa [Finset.sdiff_sdiff_eq_self (hXG _), Finset.sdiff_sdiff_eq_self (hXG _), map_inj] at this
    exact Prod.ext (map_inj.1 (key h.1)) (map_inj.1 (key h.2))
  rw [sum_image hφ, sum_product]
  refine sum_congr rfl fun Out _ => sum_congr rfl fun In _ => ?_
  simp only [φ, sdiff_sdiff_eq_sdiff_union ((hXG _).trans hS),
    sdiff_sdiff_eq_sdiff_union ((hXG _).trans hT)]

/-- The gadget vertices other than those of `X`, listed by `l`. -/
private theorem sdiff_map_eq_toFinset (g : W ↪ V) (X : Finset W) (l : List W)
    (hl : ∀ a, a ∈ l ↔ a ∉ X) : univ.map g \ X.map g = (l.map g).toFinset := by
  ext u
  simp only [mem_sdiff, mem_map, mem_univ, true_and, List.mem_toFinset, List.mem_map, hl]
  constructor
  · rintro ⟨⟨a, rfl⟩, h⟩
    exact ⟨a, fun ha => h ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, rfl⟩, fun ⟨b, hb, hba⟩ => ha (g.injective hba ▸ hb)⟩

/-- **A minor of a placed gadget, in the gadget's indices.** Without the gadget vertices of `X`
(rows) and `Y` (columns), the permanent sum over the gadget is `permOnList` of the gadget along
duplicate-free lists `rows` and `cols` of the remaining vertices. -/
theorem permOn_map_sdiff_eq_permOnList [Fintype V] [DecidableEq W] (g : W ↪ V) (M : Matrix V V R)
    {X Y : Finset W}
    {rows cols : List W} (hr : rows.Nodup) (hc : cols.Nodup)
    (hrows : ∀ a, a ∈ rows ↔ a ∉ X) (hcols : ∀ b, b ∈ cols ↔ b ∉ Y) :
    permOn M (univ.map g \ X.map g) (univ.map g \ Y.map g) =
      permOnList (fun a b => M (g a) (g b)) rows cols := by
  rw [sdiff_map_eq_toFinset g X rows hrows, sdiff_map_eq_toFinset g Y cols hcols,
    permOn_eq_permOnList _ _ _ (hr.map g.injective) (hc.map g.injective)]
  exact permOnList_map (fun u v => M u v) g rows cols

end Matrix
