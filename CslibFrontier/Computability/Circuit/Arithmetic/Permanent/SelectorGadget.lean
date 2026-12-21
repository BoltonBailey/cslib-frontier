/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Projection
public import CslibFrontier.Computability.Circuit.Arithmetic.VNP
import CslibFrontier.Foundations.Data.Matrix.Permanent
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two-entry selector gadget and repeated-selector elimination for the permanent

This module develops a `4 × 4` two-entry-to-one-entry selector-merging gadget and repeated-selector
Boolean-sum elimination for the permanent over any commutative ring `K` in which `2` is invertible
(`2 * half = 1`), extending `CslibFrontier/Computability/Circuit/Arithmetic/Permanent/BooleanSum`
from one or two occurrences of a single selector to arbitrarily many Boolean selectors occurring
arbitrarily many times [Valiant1979Algebra], [Burgisser2000],
[OrzelSrinivasanTavenasYehudayoff2025].

## Construction

1. **Exact `4 × 4` two-entry-to-one-entry selector-merging gadget (`gadgetMatrix`, `mergeMatrix`,
   `permanent_mergeMatrix`):**
   Given any square matrix `A : Matrix α α R` over a commutative ring `R` with `2 * half = 1` and
   two distinct positions `(i₁, j₁) ≠ (i₂, j₂)` both equal to an idempotent element `y`
   (`y * y = y`, in particular `y ∈ {0, 1}`), replacing those two entries by `0` and adjoining the
   `4 × 4` gadget matrix
   `!![0, -half, 1, -1; -1, half, 1, -1; 1, half, 1, 1; -1, 0, 0, y]`
   connected to `(i₁, j₁)` and `(i₂, j₂)` yields a `(|α| + 4) × (|α| + 4)` matrix with the exact
   same permanent (working uniformly even when `i₁ = i₂` or `j₁ = j₂`) and strictly one fewer
   occurrence of `y`, without adding occurrences of any other variable.
2. **Repeated-selector elimination (`isProjection_booleanSum_permanent`):**
   Working directly on specialization-matrix data `S : Fin d → Fin d → Fin (n + m) ⊕ K`, each
   Boolean selector variable is first merged down to at most one entry (adding `4` to the dimension
   per merged duplicate), then summed over `{0, 1}` using
   `Matrix.permanent_updateRow_update_zero_add_one` and a `1 × 1` scalar block `[2]` (adding `1` to
   the dimension). Because eliminating a selector never creates occurrences of any remaining
   selector, the potential `d + 4 * (# remaining selector entries) + (# remaining selectors)` is
   non-increasing, yielding an explicit polynomial dimension bound `4 * d ^ 2 + d + m` for
   `booleanSum m P`.

## Main definitions

* `Cslib.Circuits.Arithmetic.gadgetMatrix`: the `4 × 4` selector-merging gadget matrix.
* `Cslib.Circuits.Arithmetic.eraseTwo`: clear two positions of a matrix to `0`.
* `Cslib.Circuits.Arithmetic.mergeMatrix`: replace two entries `(i₁, j₁) ≠ (i₂, j₂)` of a matrix
  by the `4 × 4` selector-merging gadget.

## Main results

* `Cslib.Circuits.Arithmetic.permanent_mergeMatrix`: `mergeMatrix` preserves the permanent exactly
  for every idempotent `y` (`y * y = y`) whenever `2 * half = 1`.
* `Cslib.Circuits.Arithmetic.booleanSum_succ`: peel the last Boolean variable off `booleanSum`.
* `Cslib.Circuits.Arithmetic.isProjection_booleanSum_permanent`: sum out `m` Boolean selectors from
  any `d × d` permanent projection as a projection of the `(4 * d ^ 2 + d + m)` generic permanent.

## References

* [L. G. Valiant, *Completeness classes in algebra*][Valiant1979Algebra]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
* [I. Orzel et al., *The Algebraic Cost of a Boolean Sum*][OrzelSrinivasanTavenasYehudayoff2025]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial
open Cslib.ForMathlib.Matrix (mem_bijOn permOn permOnList permanent_eq_permOn)

universe u

/-! ### Part 1: Exact `4 × 4` two-entry-to-one-entry selector-merging gadget -/

section MergeGadget

/-- The `4 × 4` selector-merging gadget matrix with a single occurrence of `y` at `(3, 3)` and
boundary minors `(∅, ∅) ↦ 1`, `({0}, {0}) ↦ y`, `({1}, {1}) ↦ y`, `({0, 1}, {0, 1}) ↦ y`, and
zero crossovers whenever `2 * half = 1`. -/
@[expose] def gadgetMatrix {R : Type*} [CommRing R] (half y : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, -half, 1, -1;
     -1, half, 1, -1;
     1, half, 1, 1;
     -1, 0, 0, y]

/-- Clear two positions `(i₁, j₁)` and `(i₂, j₂)` of a matrix `A` to `0`. -/
@[expose] def eraseTwo {α R : Type*} [DecidableEq α] [Zero R]
    (A : Matrix α α R) (i₁ j₁ i₂ j₂ : α) : Matrix α α R :=
  Matrix.of fun i j => if (i, j) = (i₁, j₁) ∨ (i, j) = (i₂, j₂) then 0 else A i j

/-- Replace two entries `(i₁, j₁) ≠ (i₂, j₂)` of `A` by the `4 × 4` selector-merging gadget. -/
@[expose] def mergeMatrix {α R : Type*} [DecidableEq α] [CommRing R]
    (A : Matrix α α R) (i₁ j₁ i₂ j₂ : α) (half y : R) :
    Matrix (α ⊕ Fin 4) (α ⊕ Fin 4) R :=
  Matrix.fromBlocks
    (eraseTwo A i₁ j₁ i₂ j₂)
    (Matrix.of fun i k => if (i = i₁ ∧ k = 0) ∨ (i = i₂ ∧ k = 1) then 1 else 0)
    (Matrix.of fun k j => if (k = 0 ∧ j = j₁) ∨ (k = 1 ∧ j = j₂) then 1 else 0)
    (gadgetMatrix half y)

private def mergePort : Fin 2 ↪ Fin 4 :=
  ⟨![0, 1], by decide⟩

private def mergeKept (s : Finset (Fin 2)) : List (Fin 4) :=
  (if 0 ∈ s then [] else [0]) ++ (if 1 ∈ s then [] else [1]) ++ [2, 3]

private theorem mergeKept_spec : ∀ s : Finset (Fin 2),
    (mergeKept s).Nodup ∧ ∀ i, i ∈ mergeKept s ↔ i ∉ s.map mergePort := by
  decide +kernel

private theorem card_finset_fin2 : ∀ s : Finset (Fin 2),
    s.card = (if 0 ∈ s then 1 else 0) + (if 1 ∈ s then 1 else 0) := by
  decide

private theorem gadgetMatrix_minors {R : Type*} [CommRing R] {half y : R}
    (hhalf : 2 * half = 1) (hy : y * y = y) (O I : Finset (Fin 2)) :
    permOnList (gadgetMatrix half y) (mergeKept O) (mergeKept I) =
      y ^ I.card *
        permOnList (1 : Matrix (Fin 4) (Fin 4) R) (mergeKept O) (mergeKept I) := by
  rw [card_finset_fin2 I]
  by_cases ho₀ : 0 ∈ O <;> by_cases ho₁ : 1 ∈ O <;>
    by_cases hi₀ : 0 ∈ I <;> by_cases hi₁ : 1 ∈ I <;>
    simp only [mergeKept, ho₀, ho₁, hi₀, hi₁, ↓reduceIte, List.nil_append, List.cons_append,
      permOnList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.erase_cons_head, List.erase_cons_tail, beq_iff_eq, Fin.reduceEq, not_false_eq_true,
      gadgetMatrix, Matrix.of_apply, Matrix.one_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue,
      add_zero, zero_add, pow_zero, pow_one, mul_zero, zero_mul, mul_one, one_mul]
  all_goals try ring1
  · linear_combination -hy
  · linear_combination y * hhalf
  · linear_combination hhalf

/-- Scaling all entries in a fixed set of columns `C` by `y` multiplies `permOn` by
`y ^ (T ∩ C).card`. -/
private theorem permOn_scale_cols {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    {D D' : Matrix V V R} {C : Finset V} {y : R}
    (hscale : ∀ i j, D' i j = if j ∈ C then y * D i j else D i j) (S T : Finset V) :
    permOn D' S T = y ^ (T ∩ C).card * permOn D S T := by
  rw [permOn, permOn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hprod : ∏ i ∈ S, D' i (f i) =
      (∏ i ∈ S, if f i ∈ C then y else 1) * ∏ i ∈ S, D i (f i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hscale]
    split_ifs <;> simp
  obtain ⟨hmem, hinj, hsurj, -⟩ := mem_bijOn.1 hf
  have hbij : (∏ i ∈ S, if f i ∈ C then y else 1) = ∏ j ∈ T, if j ∈ C then y else 1 :=
    Finset.prod_bij (fun i _ => f i) hmem hinj
      (fun t ht => Exists.elim (hsurj t ht) fun i ⟨hi, hfi⟩ => ⟨i, hi, hfi⟩) (fun _ _ => rfl)
  rw [hprod, hbij, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    ← Finset.filter_mem_eq_inter]

/-- Expand a `fromBlocks M₀ B C H` matrix along the `Fin 4` gadget block via
`Matrix.permOn_add_of_gadget`. -/
private theorem permanent_fromBlocks_gadget {α R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] (M₀ : Matrix α α R) (B : Matrix α (Fin 4) R) (C : Matrix (Fin 4) α R)
    (H : Matrix (Fin 4) (Fin 4) R)
    (hB : ∀ i, ∀ k : Fin 4, k ≠ 0 → k ≠ 1 → B i k = 0)
    (hC : ∀ k : Fin 4, k ≠ 0 → k ≠ 1 → ∀ j, C k j = 0) :
    (Matrix.fromBlocks M₀ B C H).permanent =
      ∑ O : Finset (Fin 2), ∑ I : Finset (Fin 2),
        permOnList H (mergeKept O) (mergeKept I) *
          permOn (Matrix.fromBlocks M₀ B C 0)
            (Finset.univ \ Finset.univ.map Function.Embedding.inr ∪
              (O.map mergePort).map Function.Embedding.inr)
            (Finset.univ \ Finset.univ.map Function.Embedding.inr ∪
              (I.map mergePort).map Function.Embedding.inr) := by
  have hadd : Matrix.fromBlocks M₀ B C H =
      Matrix.fromBlocks 0 0 0 H + Matrix.fromBlocks M₀ B C 0 := by
    ext (i | i) (j | j) <;> simp
  rw [hadd, permanent_eq_permOn,
    Matrix.permOn_add_of_gadget Function.Embedding.inr mergePort mergePort _ _
      (by rintro (_ | k) hi (_ | _) <;> first | rfl | exact (hi k rfl).elim)
      (by rintro (_ | k) hj (_ | _) <;> first | rfl | exact (hj k rfl).elim)
      (by rintro k hk (x | _) <;> first | rfl | exact hC k (hk 0) (hk 1) x)
      (by rintro k hk (x | _) <;> first | rfl | exact hB x k (hk 0) (hk 1))
      (Finset.subset_univ _) (Finset.subset_univ _)]
  refine Finset.sum_congr rfl fun O _ => Finset.sum_congr rfl fun I _ => ?_
  rw [Matrix.permOn_map_sdiff_eq_permOnList _ _ (mergeKept_spec O).1 (mergeKept_spec I).1
    (mergeKept_spec O).2 (mergeKept_spec I).2]
  rfl

/-- Replacing `gadgetMatrix half y` by the identity block while scaling the two entry ports by `y`
preserves the permanent whenever `2 * half = 1` and `y * y = y`. -/
private theorem permanent_mergeMatrix_eq_relays {α R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] (A : Matrix α α R) (i₁ j₁ i₂ j₂ : α) {half y : R}
    (hhalf : 2 * half = 1) (hy : y * y = y) :
    (mergeMatrix A i₁ j₁ i₂ j₂ half y).permanent =
      (Matrix.fromBlocks (eraseTwo A i₁ j₁ i₂ j₂)
        (Matrix.of fun i (k : Fin 4) => if (i = i₁ ∧ k = 0) ∨ (i = i₂ ∧ k = 1) then y else 0)
        (Matrix.of fun (k : Fin 4) j => if (k = 0 ∧ j = j₁) ∨ (k = 1 ∧ j = j₂) then 1 else 0)
        (1 : Matrix (Fin 4) (Fin 4) R)).permanent := by
  let M₀ := eraseTwo A i₁ j₁ i₂ j₂
  let B : Matrix α (Fin 4) R :=
    Matrix.of fun i k => if (i = i₁ ∧ k = 0) ∨ (i = i₂ ∧ k = 1) then 1 else 0
  let By : Matrix α (Fin 4) R :=
    Matrix.of fun i k => if (i = i₁ ∧ k = 0) ∨ (i = i₂ ∧ k = 1) then y else 0
  let C : Matrix (Fin 4) α R :=
    Matrix.of fun k j => if (k = 0 ∧ j = j₁) ∨ (k = 1 ∧ j = j₂) then 1 else 0
  change (Matrix.fromBlocks M₀ B C (gadgetMatrix half y)).permanent =
    (Matrix.fromBlocks M₀ By C 1).permanent
  rw [permanent_fromBlocks_gadget M₀ B C (gadgetMatrix half y)
      (fun _ _ h0 h1 => by simp [B, h0, h1]) (fun _ h0 h1 _ => by simp [C, h0, h1]),
    permanent_fromBlocks_gadget M₀ By C 1
      (fun _ _ h0 h1 => by simp [By, h0, h1]) (fun _ h0 h1 _ => by simp [C, h0, h1])]
  refine Finset.sum_congr rfl fun O _ => Finset.sum_congr rfl fun I _ => ?_
  let ports : Finset (α ⊕ Fin 4) := (Finset.univ.map mergePort).map Function.Embedding.inr
  have hscale : ∀ x z, Matrix.fromBlocks M₀ By C 0 x z =
      if z ∈ ports then y * Matrix.fromBlocks M₀ B C 0 x z else Matrix.fromBlocks M₀ B C 0 x z := by
    rintro (i | k) (j | l)
    · simp [ports]
    · fin_cases l <;> simp [ports, mergePort, B, By, Fin.exists_fin_two]
    · simp [ports]
    · simp
  have hinter :
      (Finset.univ \ Finset.univ.map Function.Embedding.inr ∪
        (I.map mergePort).map Function.Embedding.inr) ∩ ports =
      (I.map mergePort).map Function.Embedding.inr := by
    ext (i | k)
    · simp [ports]
    · simp only [ports, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_map,
        Finset.mem_univ, Function.Embedding.inr_apply, true_and, Sum.inr.injEq, exists_eq_right]
      grind
  rw [permOn_scale_cols hscale, hinter, Finset.card_map, Finset.card_map,
    gadgetMatrix_minors hhalf hy]
  ring

/-- Contracting two unit-self-loop relay vertices of weights `(y, 1)` on `Fin (n + 1)` adds `y` at
`(i₁, j₁)` and `(i₂, j₂)`. -/
private theorem permanent_fromBlocks_two_relays {n : ℕ} {R : Type*} [CommRing R]
    (M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i₁ j₁ i₂ j₂ : Fin (n + 1)) (y : R) :
    (Matrix.fromBlocks M₀
      (Matrix.of fun i (k : Fin 2) => if (i = i₁ ∧ k = 0) ∨ (i = i₂ ∧ k = 1) then y else 0)
      (Matrix.of fun (k : Fin 2) j => if (k = 0 ∧ j = j₁) ∨ (k = 1 ∧ j = j₂) then 1 else 0)
      (1 : Matrix (Fin 2) (Fin 2) R)).permanent =
      ((M₀ + Matrix.of fun i j => if i = i₁ ∧ j = j₁ then y else 0) +
        Matrix.of fun i j => if i = i₂ ∧ j = j₂ then y else 0).permanent := by
  let e2 : Fin (n + 1) ⊕ Fin 2 ≃ Fin (n + 3) := finSumFinEquiv (m := n + 1) (n := 2)
  let M : Matrix (Fin (n + 3)) (Fin (n + 3)) R :=
    (Matrix.fromBlocks M₀
      (Matrix.of fun i (k : Fin 2) => if (i = i₁ ∧ k = 0) ∨ (i = i₂ ∧ k = 1) then y else 0)
      (Matrix.of fun (k : Fin 2) j => if (k = 0 ∧ j = j₁) ∨ (k = 1 ∧ j = j₂) then 1 else 0)
      (1 : Matrix (Fin 2) (Fin 2) R)).submatrix e2.symm e2.symm
  have hlast1 : e2.symm (Fin.last (n + 2)) = Sum.inr 1 :=
    e2.symm_apply_eq.2 (Fin.ext (by simp [e2]))
  have hlast0 : e2.symm (Fin.last (n + 1)).castSucc = Sum.inr 0 :=
    e2.symm_apply_eq.2 (Fin.ext (by simp [e2]))
  have hcast (i : Fin (n + 1)) : e2.symm i.castSucc.castSucc = Sum.inl i :=
    e2.symm_apply_eq.2 (Fin.ext (by simp [e2]))
  rw [← Cslib.ForMathlib.Matrix.permanent_submatrix_equiv e2.symm]
  change M.permanent = _
  rw [Matrix.permanent_eq_of_relay M i₂.castSucc j₂.castSucc y 1
    (by simp [M, hlast1])
    (Fin.lastCases (by simp [M, hlast1, hlast0, Ne.symm (Fin.castSucc_ne_last _)])
      (fun x => by simp [M, hlast1, hcast x]))
    (Fin.lastCases (by simp [M, hlast1, hlast0, Ne.symm (Fin.castSucc_ne_last _)])
      (fun x => by simp [M, hlast1, hcast x])),
    Matrix.permanent_eq_of_relay _ i₁ j₁ y 1
      (by simp [M, hlast0, Ne.symm (Fin.castSucc_ne_last _)])
      (fun j => by simp [M, hlast0, hcast j, Ne.symm (Fin.castSucc_ne_last _)])
      (fun i => by simp [M, hlast0, hcast i, Ne.symm (Fin.castSucc_ne_last _)])]
  congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.of_apply, mul_one, M, hcast,
    Matrix.fromBlocks_apply₁₁, Fin.castSucc_inj]
  ring

/-- **Exact `4 × 4` two-entry-to-one-entry selector-merging identity:**
replacing two distinct entries `(i₁, j₁) ≠ (i₂, j₂)` equal to an idempotent `y` (`y * y = y`) by
the `4 × 4` gadget `mergeMatrix` preserves the permanent identically whenever `2 * half = 1`. -/
theorem permanent_mergeMatrix {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (A : Matrix α α R) (i₁ j₁ i₂ j₂ : α) (hne : (i₁, j₁) ≠ (i₂, j₂))
    {half y : R} (hhalf : 2 * half = 1) (hy : y * y = y)
    (h₁ : A i₁ j₁ = y) (h₂ : A i₂ j₂ = y) :
    (mergeMatrix A i₁ j₁ i₂ j₂ half y).permanent = A.permanent := by
  rw [permanent_mergeMatrix_eq_relays A i₁ j₁ i₂ j₂ hhalf hy]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨i₁⟩).ne'
  obtain ⟨e⟩ : Nonempty (α ≃ Fin (n + 1)) := ⟨Fintype.equivFinOfCardEq hn⟩
  let e4 : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
    (finCongr (show 4 = 2 + 2 by decide)).trans finSumFinEquiv.symm
  have he4 : e4.symm (Sum.inl 0) = 0 ∧ e4.symm (Sum.inl 1) = 1 ∧
      e4.symm (Sum.inr 0) = 2 ∧ e4.symm (Sum.inr 1) = 3 := by decide
  let eqv : (Fin (n + 1) ⊕ Fin 2) ⊕ Fin 2 ≃ α ⊕ Fin 4 :=
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr e.symm e4.symm)
  let M₀' : Matrix (Fin (n + 1)) (Fin (n + 1)) R := (eraseTwo A i₁ j₁ i₂ j₂).submatrix e.symm e.symm
  have hsub :
      (Matrix.fromBlocks (eraseTwo A i₁ j₁ i₂ j₂)
        (Matrix.of fun i (k : Fin 4) => if (i = i₁ ∧ k = 0) ∨ (i = i₂ ∧ k = 1) then y else 0)
        (Matrix.of fun (k : Fin 4) j => if (k = 0 ∧ j = j₁) ∨ (k = 1 ∧ j = j₂) then 1 else 0)
        (1 : Matrix (Fin 4) (Fin 4) R)).submatrix eqv eqv =
      Matrix.fromBlocks
        (Matrix.fromBlocks M₀'
          (Matrix.of fun i (k : Fin 2) =>
            if (i = e i₁ ∧ k = 0) ∨ (i = e i₂ ∧ k = 1) then y else 0)
          (Matrix.of fun (k : Fin 2) j =>
            if (k = 0 ∧ j = e j₁) ∨ (k = 1 ∧ j = e j₂) then 1 else 0)
          (1 : Matrix (Fin 2) (Fin 2) R))
        0 0 (1 : Matrix (Fin 2) (Fin 2) R) := by
    ext ((i | k) | k) ((j | l) | l)
    all_goals try fin_cases k
    all_goals try fin_cases l
    all_goals simp [eqv, he4, e.symm_apply_eq, M₀']
  rw [← Cslib.ForMathlib.Matrix.permanent_submatrix_equiv eqv, hsub,
    Matrix.permanent_fromBlocks_zero, Matrix.permanent_one, mul_one,
    permanent_fromBlocks_two_relays, ← Cslib.ForMathlib.Matrix.permanent_submatrix_equiv e.symm A]
  congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.of_apply, M₀', Matrix.submatrix_apply, eraseTwo,
    ← e.symm_apply_eq, Prod.mk.injEq]
  split_ifs <;> grind

end MergeGadget

/-! ### Part 2: Repeated-selector elimination for `booleanSum` on permanent projections -/

section BooleanSumElimination

/-- Peeling off the last Boolean variable of `booleanSum`. -/
theorem booleanSum_succ {K : Type u} [CommSemiring K] {n m : ℕ}
    (P : MvPolynomial (Fin (n + (m + 1))) K) :
    booleanSum (m + 1) P = booleanSum m (booleanSum 1 P) := by
  simp only [booleanSum, map_sum]
  rw [← (Fin.snocEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [projection_projection]
  congr 2
  funext i
  induction i using Fin.addCases with
  | left i =>
    have hcast : Fin.castAdd (m + 1) i = Fin.castAdd 1 (Fin.castAdd m i) := Fin.ext (by simp)
    rw [hcast]
    simp only [booleanAssignment, Fin.append_left, Sum.elim_inl]
    rw [← hcast, Fin.append_left]
  | right j =>
    induction j using Fin.lastCases with
    | last =>
      have hlast : Fin.natAdd n (Fin.last m) = Fin.natAdd (n + m) (0 : Fin 1) := Fin.ext (by simp)
      rw [hlast]
      simp only [booleanAssignment, Fin.append_right, Sum.elim_inr]
      rw [← hlast, Fin.append_right]
      simp [Fin.snoc_last]
    | cast j =>
      have hmid : Fin.natAdd n j.castSucc = Fin.castAdd 1 (Fin.natAdd n j) := Fin.ext (by simp)
      rw [hmid]
      simp only [booleanAssignment, Fin.append_left, Sum.elim_inl]
      rw [← hmid, Fin.append_right, Fin.append_right]
      simp [Fin.snoc_castSucc]

variable {K : Type u} [CommRing K]

/-- Build a specialization matrix from explicit `Fin k ⊕ K` entry data. -/
private noncomputable def substMatrix {d k : ℕ} (S : Fin d → Fin d → Fin k ⊕ K) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin k) K) :=
  Matrix.of fun i j => Sum.elim MvPolynomial.X MvPolynomial.C (S i j)

private lemma isSubstMatrix_substMatrix {d k : ℕ} (S : Fin d → Fin d → Fin k ⊕ K) :
    IsSubstMatrix (substMatrix S) :=
  fun i j => ⟨S i j, rfl⟩

/-- Pure syntactic test for whether a substitution entry equals variable `v` (avoiding `Nontrivial`
or `DecidableEq K` assumptions). -/
private def isVarEntry {k : ℕ} (v : Fin k) : Fin k ⊕ K → Bool
  | .inl w => decide (w = v)
  | .inr _ => false

omit [CommRing K] in
private lemma isVarEntry_eq_true_iff {k : ℕ} (v : Fin k) (s : Fin k ⊕ K) :
    isVarEntry v s = true ↔ s = .inl v := by
  cases s <;> simp [isVarEntry]

/-- Set of matrix positions whose substitution entry is syntactically variable `v`. -/
private def varPos {d k : ℕ} (S : Fin d → Fin d → Fin k ⊕ K) (v : Fin k) :
    Finset (Fin d × Fin d) :=
  Finset.univ.filter fun p => isVarEntry v (S p.1 p.2) = true

omit [CommRing K] in
private lemma mem_varPos_iff {d k : ℕ} (S : Fin d → Fin d → Fin k ⊕ K) (v : Fin k)
    (p : Fin d × Fin d) :
    p ∈ varPos S v ↔ S p.1 p.2 = .inl v := by
  simp [varPos, isVarEntry_eq_true_iff]

/-- Replace the last variable `Fin.last k` in a substitution entry by constant `c : K`. -/
private def replaceLastEntry {k : ℕ} (c : K) : Fin (k + 1) ⊕ K → Fin k ⊕ K
  | .inl i => Fin.lastCases (.inr c) .inl i
  | .inr a => .inr a

omit [CommRing K] in
private lemma replaceLastEntry_eq_of_ne_last {k : ℕ} {s : Fin (k + 1) ⊕ K}
    (hs : s ≠ .inl (Fin.last k)) (c₁ c₂ : K) :
    replaceLastEntry c₁ s = replaceLastEntry c₂ s := by
  cases s with
  | inr a => rfl
  | inl w =>
    induction w using Fin.lastCases with
    | last => exact absurd rfl hs
    | cast u => simp [replaceLastEntry]

/-- Evaluate the last variable `Fin.last k` of substitution data `S` at Boolean `b`. -/
private def evalLast {d k : ℕ} (b : Bool) (S : Fin d → Fin d → Fin (k + 1) ⊕ K) :
    Fin d → Fin d → Fin k ⊕ K :=
  fun i j => replaceLastEntry (bif b then 1 else 0) (S i j)

private lemma projection_booleanAssignment_one_substMatrix {d k : ℕ} (b : Bool)
    (S : Fin d → Fin d → Fin (k + 1) ⊕ K) :
    projection (booleanAssignment (n := k) (fun _ : Fin 1 => b)) (substMatrix S).permanent =
      (substMatrix (evalLast b S)).permanent := by
  rw [AlgHom.map_permanent]
  refine congrArg Matrix.permanent (Matrix.ext fun i j => ?_)
  simp only [substMatrix, evalLast, Matrix.map_apply, Matrix.of_apply]
  cases S i j with
  | inr c => simp [replaceLastEntry]
  | inl w =>
    induction w using Fin.lastCases with
    | last =>
      have hlast : Fin.last k = Fin.natAdd k (0 : Fin 1) := Fin.ext (by simp)
      rw [hlast, Sum.elim_inl, projection_X, booleanAssignment, Fin.append_right, Sum.elim_inr,
        ← hlast]
      simp [replaceLastEntry]
    | cast u =>
      simp only [Sum.elim_inl, projection_X, booleanAssignment, replaceLastEntry,
        Fin.lastCases_castSucc]
      rw [show u.castSucc = Fin.castAdd 1 u from rfl, Fin.append_left, Sum.elim_inl]

private lemma booleanSum_one_substMatrix {d k : ℕ} (S : Fin d → Fin d → Fin (k + 1) ⊕ K) :
    booleanSum 1 (substMatrix S).permanent =
      (substMatrix (evalLast false S)).permanent + (substMatrix (evalLast true S)).permanent := by
  rw [booleanSum, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
  exact congrArg₂ (· + ·)
    (projection_booleanAssignment_one_substMatrix false S)
    (projection_booleanAssignment_one_substMatrix true S)

/-- Substitution-entry data for the `4 × 4` selector-merging gadget. -/
private def gadgetSubst {k : ℕ} (half : K) (v : Fin k) : Fin 4 → Fin 4 → Fin k ⊕ K
  | 0, 0 => .inr 0
  | 0, 1 => .inr (-half)
  | 0, 2 => .inr 1
  | 0, 3 => .inr (-1)
  | 1, 0 => .inr (-1)
  | 1, 1 => .inr half
  | 1, 2 => .inr 1
  | 1, 3 => .inr (-1)
  | 2, 0 => .inr 1
  | 2, 1 => .inr half
  | 2, 2 => .inr 1
  | 2, 3 => .inr 1
  | 3, 0 => .inr (-1)
  | 3, 1 => .inr 0
  | 3, 2 => .inr 0
  | 3, 3 => .inl v

/-- Raw `(Fin d ⊕ Fin 4)` substitution data obtained by merging two entries of `Fin.last k`. -/
private def mergeSubstRaw {d k : ℕ} (S : Fin d → Fin d → Fin (k + 1) ⊕ K)
    (i₁ j₁ i₂ j₂ : Fin d) (half : K) :
    (Fin d ⊕ Fin 4) → (Fin d ⊕ Fin 4) → Fin (k + 1) ⊕ K
  | .inl i, .inl j => if (i, j) = (i₁, j₁) ∨ (i, j) = (i₂, j₂) then .inr 0 else S i j
  | .inl i, .inr c => if (i = i₁ ∧ c = 0) ∨ (i = i₂ ∧ c = 1) then .inr 1 else .inr 0
  | .inr r, .inl j => if (r = 0 ∧ j = j₁) ∨ (r = 1 ∧ j = j₂) then .inr 1 else .inr 0
  | .inr r, .inr c => gadgetSubst half (Fin.last k) r c

/-- Reindexed `Fin (d + 4)` substitution data obtained by merging two entries of `Fin.last k`. -/
private def mergeSubst {d k : ℕ} (S : Fin d → Fin d → Fin (k + 1) ⊕ K)
    (i₁ j₁ i₂ j₂ : Fin d) (half : K) :
    Fin (d + 4) → Fin (d + 4) → Fin (k + 1) ⊕ K :=
  fun i j => mergeSubstRaw S i₁ j₁ i₂ j₂ half (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

private lemma evalLast_mergeSubst_permanent {d k : ℕ} (S : Fin d → Fin d → Fin (k + 1) ⊕ K)
    (i₁ j₁ i₂ j₂ : Fin d) (hne : (i₁, j₁) ≠ (i₂, j₂)) {half : K} (hhalf : 2 * half = 1)
    (h₁ : S i₁ j₁ = .inl (Fin.last k)) (h₂ : S i₂ j₂ = .inl (Fin.last k)) (b : Bool) :
    (substMatrix (evalLast b (mergeSubst S i₁ j₁ i₂ j₂ half))).permanent =
      (substMatrix (evalLast b S)).permanent := by
  let y : MvPolynomial (Fin k) K := MvPolynomial.C (bif b then (1 : K) else 0)
  have hsub : substMatrix (evalLast b (mergeSubst S i₁ j₁ i₂ j₂ half)) =
      (mergeMatrix (substMatrix (evalLast b S)) i₁ j₁ i₂ j₂ (MvPolynomial.C half) y).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    simp only [substMatrix, evalLast, mergeSubst, Matrix.of_apply, Matrix.submatrix_apply]
    cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j
    · simp only [mergeSubstRaw, mergeMatrix, Matrix.fromBlocks_apply₁₁, eraseTwo, Matrix.of_apply]
      split_ifs <;> simp [replaceLastEntry]
    · simp only [mergeSubstRaw, mergeMatrix, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
      split_ifs <;> simp [replaceLastEntry]
    · simp only [mergeSubstRaw, mergeMatrix, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
      split_ifs <;> simp [replaceLastEntry]
    · rename_i r c
      fin_cases r <;> fin_cases c <;>
        simp [mergeSubstRaw, mergeMatrix, gadgetMatrix, gadgetSubst, replaceLastEntry, y]
  rw [hsub, Cslib.ForMathlib.Matrix.permanent_submatrix_equiv]
  exact permanent_mergeMatrix (substMatrix (evalLast b S)) i₁ j₁ i₂ j₂ hne
    (by rw [← map_ofNat MvPolynomial.C 2, ← map_mul, hhalf, map_one])
    (by cases b <;> simp [y])
    (by simp [substMatrix, evalLast, h₁, replaceLastEntry, y])
    (by simp [substMatrix, evalLast, h₂, replaceLastEntry, y])

/-- Canonical embedding of `Fin d × Fin d` into `Fin (d + r) × Fin (d + r)` via `finSumFinEquiv`. -/
private def finSumInlProd (d r : ℕ) (p : Fin d × Fin d) : Fin (d + r) × Fin (d + r) :=
  (finSumFinEquiv (.inl p.1), finSumFinEquiv (.inl p.2))

private lemma finSumInlProd_injective (d r : ℕ) : Function.Injective (finSumInlProd d r) :=
  fun _ _ hpq =>
    Prod.ext (Sum.inl.inj (finSumFinEquiv.injective (congrArg Prod.fst hpq)))
      (Sum.inl.inj (finSumFinEquiv.injective (congrArg Prod.snd hpq)))

private lemma mergeSubstRaw_eq_inl_iff {d k : ℕ} (S : Fin d → Fin d → Fin (k + 1) ⊕ K)
    (i₁ j₁ i₂ j₂ : Fin d) (half : K) (a b : Fin d ⊕ Fin 4) (w : Fin (k + 1)) :
    mergeSubstRaw S i₁ j₁ i₂ j₂ half a b = .inl w ↔
      (∃ r c : Fin d, a = .inl r ∧ b = .inl c ∧
        (r, c) ≠ (i₁, j₁) ∧ (r, c) ≠ (i₂, j₂) ∧ S r c = .inl w) ∨
      (a = .inr 3 ∧ b = .inr 3 ∧ w = Fin.last k) := by
  cases a <;> cases b
  · simp only [mergeSubstRaw]
    split_ifs <;> grind
  · simp only [mergeSubstRaw]
    split_ifs <;> simp
  · simp only [mergeSubstRaw]
    split_ifs <;> simp
  · rename_i r c
    fin_cases r <;> fin_cases c <;> simp [mergeSubstRaw, gadgetSubst, eq_comm]

private lemma card_varPos_mergeSubst_last {d k : ℕ} (S : Fin d → Fin d → Fin (k + 1) ⊕ K)
    (i₁ j₁ i₂ j₂ : Fin d) (hne : (i₁, j₁) ≠ (i₂, j₂)) (half : K)
    (h₁ : S i₁ j₁ = .inl (Fin.last k)) (h₂ : S i₂ j₂ = .inl (Fin.last k)) :
    (varPos (mergeSubst S i₁ j₁ i₂ j₂ half) (Fin.last k)).card =
      (varPos S (Fin.last k)).card - 1 := by
  let corner : Fin (d + 4) × Fin (d + 4) :=
    (finSumFinEquiv (.inr 3), finSumFinEquiv (.inr 3))
  have himg : varPos (mergeSubst S i₁ j₁ i₂ j₂ half) (Fin.last k) =
      insert corner ((((varPos S (Fin.last k)).erase (i₁, j₁)).erase (i₂, j₂)).image
        (finSumInlProd d 4)) := by
    ext ⟨p₁, p₂⟩
    simp only [mem_varPos_iff, mergeSubst, mergeSubstRaw_eq_inl_iff, Finset.mem_insert,
      Finset.mem_image, Finset.mem_erase, finSumInlProd, corner, Prod.mk.injEq, Prod.exists,
      and_true, finSumFinEquiv.symm_apply_eq]
    grind
  rw [himg]
  have hnotmem : corner ∉
      ((((varPos S (Fin.last k)).erase (i₁, j₁)).erase (i₂, j₂)).image (finSumInlProd d 4)) := by
    simp only [Finset.mem_image, finSumInlProd, corner, Prod.mk.injEq, Equiv.apply_eq_iff_eq,
      reduceCtorEq, and_false, exists_false, not_false_eq_true]
  finset_card [finSumInlProd_injective d 4, (mem_varPos_iff S (Fin.last k) (i₁, j₁)).2 h₁,
    (mem_varPos_iff S (Fin.last k) (i₂, j₂)).2 h₂]

private lemma card_varPos_mergeSubst_castSucc {d k : ℕ} (S : Fin d → Fin d → Fin (k + 1) ⊕ K)
    (i₁ j₁ i₂ j₂ : Fin d) (half : K)
    (h₁ : S i₁ j₁ = .inl (Fin.last k)) (h₂ : S i₂ j₂ = .inl (Fin.last k)) (v : Fin k) :
    (varPos (mergeSubst S i₁ j₁ i₂ j₂ half) v.castSucc).card =
      (varPos S v.castSucc).card := by
  have himg : varPos (mergeSubst S i₁ j₁ i₂ j₂ half) v.castSucc =
      (varPos S v.castSucc).image (finSumInlProd d 4) := by
    ext ⟨p₁, p₂⟩
    simp only [mem_varPos_iff, mergeSubst, mergeSubstRaw_eq_inl_iff, Finset.mem_image,
      finSumInlProd, Prod.mk.injEq, Prod.exists, Fin.castSucc_ne_last, and_false, or_false,
      finSumFinEquiv.symm_apply_eq]
    grind [Fin.castSucc_ne_last]
  rw [himg, Finset.card_image_of_injective _ (finSumInlProd_injective d 4)]

/-- Reduce the occurrence count of `Fin.last k` in specialization data `S` to at most `1`,
adding at most `4 * (varPos S (Fin.last k)).card` to the matrix dimension and preserving all
other variables' occurrence counts. -/
private lemma reduceLastVar {k : ℕ} {half : K} (hhalf : 2 * half = 1) :
    ∀ (c d : ℕ) (S : Fin d → Fin d → Fin (k + 1) ⊕ K),
      (varPos S (Fin.last k)).card = c →
      ∃ (d' : ℕ) (S' : Fin d' → Fin d' → Fin (k + 1) ⊕ K),
        d' ≤ d + 4 * c ∧
        (varPos S' (Fin.last k)).card ≤ 1 ∧
        (∀ b : Bool, (substMatrix (evalLast b S')).permanent =
          (substMatrix (evalLast b S)).permanent) ∧
        (∀ v : Fin k, (varPos S' v.castSucc).card = (varPos S v.castSucc).card) := by
  intro c
  induction c with
  | zero => exact fun d S hc => ⟨d, S, by omega, by omega, fun _ => rfl, fun _ => rfl⟩
  | succ c ih =>
    intro d S hc
    by_cases hle : c = 0
    · exact ⟨d, S, by omega, by omega, fun _ => rfl, fun _ => rfl⟩
    · obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ :=
        Finset.one_lt_card.1 (by omega : 1 < (varPos S (Fin.last k)).card)
      have h₁ := (mem_varPos_iff S _ _).1 hp₁
      have h₂ := (mem_varPos_iff S _ _).1 hp₂
      let S₁ := mergeSubst S p₁.1 p₁.2 p₂.1 p₂.2 half
      have hcard₁ : (varPos S₁ (Fin.last k)).card = c := by
        rw [card_varPos_mergeSubst_last S p₁.1 p₁.2 p₂.1 p₂.2 hne half h₁ h₂, hc]
        omega
      obtain ⟨d', S', hd', hle1, hperm, hother⟩ := ih (d + 4) S₁ hcard₁
      exact ⟨d', S', by omega, hle1,
        fun b => (hperm b).trans
          (evalLast_mergeSubst_permanent S p₁.1 p₁.2 p₂.1 p₂.2 hne hhalf h₁ h₂ b),
        fun v => (hother v).trans
          (card_varPos_mergeSubst_castSucc S p₁.1 p₁.2 p₂.1 p₂.2 half h₁ h₂ v)⟩

/-- Adjoin a `1 × 1` diagonal block `[2]` to specialization data `T`. -/
private def blockTwoSubst {d k : ℕ} (T : Fin d → Fin d → Fin k ⊕ K) :
    Fin (d + 1) → Fin (d + 1) → Fin k ⊕ K :=
  fun i j =>
    match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | .inl r, .inl c => T r c
    | .inr _, .inr _ => .inr 2
    | _, _ => .inr 0

private lemma substMatrix_blockTwoSubst_permanent {d k : ℕ} (T : Fin d → Fin d → Fin k ⊕ K) :
    (substMatrix (blockTwoSubst T)).permanent = 2 * (substMatrix T).permanent := by
  have hsub : substMatrix (blockTwoSubst T) =
      (Matrix.fromBlocks (substMatrix T) 0 0
          (Matrix.of fun _ _ : Fin 1 => MvPolynomial.C 2)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    simp only [substMatrix, blockTwoSubst, Matrix.of_apply, Matrix.submatrix_apply]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp [map_zero]
  rw [hsub, Cslib.ForMathlib.Matrix.permanent_submatrix_equiv, Matrix.permanent_fromBlocks_zero,
    Matrix.permanent_unique (Matrix.of fun _ _ : Fin 1 => MvPolynomial.C (2 : K)),
    Matrix.of_apply, map_ofNat, mul_comm]

private lemma card_varPos_blockTwoSubst {d k : ℕ} (T : Fin d → Fin d → Fin k ⊕ K) (v : Fin k) :
    (varPos (blockTwoSubst T) v).card = (varPos T v).card := by
  have himg : varPos (blockTwoSubst T) v = (varPos T v).image (finSumInlProd d 1) := by
    ext ⟨p₁, p₂⟩
    simp only [mem_varPos_iff, blockTwoSubst, Finset.mem_image, finSumInlProd, Prod.mk.injEq,
      Prod.exists]
    cases h1 : finSumFinEquiv.symm p₁ <;> cases h2 : finSumFinEquiv.symm p₂ <;>
      simp only [finSumFinEquiv.symm_apply_eq.1 h1, finSumFinEquiv.symm_apply_eq.1 h2,
        Equiv.apply_eq_iff_eq, Sum.inl.injEq, reduceCtorEq, false_and, and_false, exists_false,
        exists_eq_right_right, exists_eq_right]
  rw [himg, Finset.card_image_of_injective _ (finSumInlProd_injective d 1)]

omit [CommRing K] in
private lemma card_varPos_replaceLast {d k : ℕ} (S : Fin d → Fin d → Fin (k + 1) ⊕ K)
    (c : K) (v : Fin k) :
    (varPos (fun i j => replaceLastEntry c (S i j)) v).card = (varPos S v.castSucc).card := by
  congr 1
  ext p
  simp only [mem_varPos_iff]
  cases S p.1 p.2 with
  | inr a => simp [replaceLastEntry]
  | inl w =>
    induction w using Fin.lastCases with
    | last => simp [replaceLastEntry, (Fin.castSucc_ne_last v).symm]
    | cast u => simp [replaceLastEntry, Fin.castSucc_inj]

private lemma elimLastVar_zero {d k : ℕ} (S : Fin d → Fin d → Fin (k + 1) ⊕ K)
    (h0 : (varPos S (Fin.last k)).card = 0) :
    ∃ T : Fin (d + 1) → Fin (d + 1) → Fin k ⊕ K,
      (substMatrix T).permanent =
        (substMatrix (evalLast false S)).permanent + (substMatrix (evalLast true S)).permanent ∧
      ∀ v : Fin k, (varPos T v).card = (varPos S v.castSucc).card := by
  let T : Fin d → Fin d → Fin k ⊕ K := fun i j => replaceLastEntry 0 (S i j)
  refine ⟨blockTwoSubst T, ?_, fun v => by rw [card_varPos_blockTwoSubst, card_varPos_replaceLast]⟩
  have hno (i j : Fin d) : S i j ≠ .inl (Fin.last k) := fun hij =>
    Finset.notMem_empty (i, j) (Finset.card_eq_zero.1 h0 ▸ (mem_varPos_iff S _ _).2 hij)
  have ht : evalLast true S = T := funext fun i => funext fun j =>
    replaceLastEntry_eq_of_ne_last (hno i j) 1 0
  rw [substMatrix_blockTwoSubst_permanent, ht, show evalLast false S = T from rfl, two_mul]

private lemma elimLastVar_one {d k : ℕ} {half : K} (hhalf : 2 * half = 1)
    (S : Fin d → Fin d → Fin (k + 1) ⊕ K) (h1 : (varPos S (Fin.last k)).card = 1) :
    ∃ T : Fin (d + 1) → Fin (d + 1) → Fin k ⊕ K,
      (substMatrix T).permanent =
        (substMatrix (evalLast false S)).permanent + (substMatrix (evalLast true S)).permanent ∧
      ∀ v : Fin k, (varPos T v).card = (varPos S v.castSucc).card := by
  obtain ⟨⟨i₀, j₀⟩, huniq⟩ := Finset.card_eq_one.1 h1
  let T : Fin d → Fin d → Fin k ⊕ K := fun i j => replaceLastEntry half (S i j)
  have heq_iff (i j : Fin d) : S i j = .inl (Fin.last k) ↔ (i, j) = (i₀, j₀) := by
    rw [← mem_varPos_iff S (Fin.last k) (i, j), huniq, Finset.mem_singleton]
  refine ⟨blockTwoSubst T, ?_, fun v => by rw [card_varPos_blockTwoSubst, card_varPos_replaceLast]⟩
  have hupd (b : K) :
      substMatrix (fun i j => replaceLastEntry b (S i j)) =
        (substMatrix T).updateRow i₀
          (Function.update (substMatrix T i₀) j₀ (MvPolynomial.C b)) := by
    refine Matrix.ext fun i j => ?_
    simp only [substMatrix, T, Matrix.of_apply, Matrix.updateRow_apply, Function.update_apply]
    split_ifs with hi hj
    · simp [(heq_iff i j).2 (Prod.ext hi hj), replaceLastEntry]
    · subst hi
      exact congrArg (Sum.elim MvPolynomial.X MvPolynomial.C)
        (replaceLastEntry_eq_of_ne_last (fun h => hj (Prod.mk.inj ((heq_iff i j).1 h)).2) b half)
    · exact congrArg (Sum.elim MvPolynomial.X MvPolynomial.C)
        (replaceLastEntry_eq_of_ne_last (fun h => hi (Prod.mk.inj ((heq_iff i j).1 h)).1) b half)
  have hT_eq : (substMatrix T).updateRow i₀
      (Function.update (substMatrix T i₀) j₀ (MvPolynomial.C half)) = substMatrix T :=
    (hupd half).symm
  rw [substMatrix_blockTwoSubst_permanent]
  change 2 * (substMatrix T).permanent =
    (substMatrix (fun i j => replaceLastEntry 0 (S i j))).permanent +
      (substMatrix (fun i j => replaceLastEntry 1 (S i j))).permanent
  rw [hupd 0, hupd 1, map_zero, map_one,
    Matrix.permanent_updateRow_update_zero_add_one (substMatrix T) i₀ j₀
      (MvPolynomial.C half) (by rw [← map_ofNat MvPolynomial.C 2, ← map_mul, hhalf, map_one]),
    hT_eq]

/-- Eliminate the last Boolean variable `Fin.last k` from specialization data `S`, increasing
dimension by at most `4 * (varPos S (Fin.last k)).card + 1` and preserving the occurrence count
of every remaining variable `v : Fin k`. -/
private lemma elimLastVar {d k : ℕ} {half : K} (hhalf : 2 * half = 1)
    (S : Fin d → Fin d → Fin (k + 1) ⊕ K) :
    ∃ (d' : ℕ) (S' : Fin d' → Fin d' → Fin k ⊕ K),
      d' ≤ d + 4 * (varPos S (Fin.last k)).card + 1 ∧
      (substMatrix S').permanent = booleanSum 1 (substMatrix S).permanent ∧
      ∀ v : Fin k, (varPos S' v).card = (varPos S v.castSucc).card := by
  obtain ⟨d₁, S₁, hd₁, hle1, hperm₁, hother₁⟩ := reduceLastVar hhalf _ d S rfl
  have ⟨S', hperm', hvar'⟩ : ∃ T : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin k ⊕ K,
      (substMatrix T).permanent =
        (substMatrix (evalLast false S₁)).permanent + (substMatrix (evalLast true S₁)).permanent ∧
      ∀ v : Fin k, (varPos T v).card = (varPos S₁ v.castSucc).card :=
    (Nat.le_one_iff_eq_zero_or_eq_one.1 hle1).elim (elimLastVar_zero S₁) (elimLastVar_one hhalf S₁)
  exact ⟨d₁ + 1, S', by omega,
    by rw [hperm', hperm₁ false, hperm₁ true, ← booleanSum_one_substMatrix],
    fun v => (hvar' v).trans (hother₁ v)⟩

/-- Inductively eliminate all `m` Boolean selector variables using the non-increasing potential
`d + 4 * (∑ r : Fin m, (varPos S (Fin.natAdd n r)).card) + m`. -/
private lemma elimAllSelectors {n : ℕ} {half : K} (hhalf : 2 * half = 1) :
    ∀ (m d : ℕ) (S : Fin d → Fin d → Fin (n + m) ⊕ K),
      ∃ (d' : ℕ) (S' : Fin d' → Fin d' → Fin n ⊕ K),
        d' ≤ d + 4 * (∑ r : Fin m, (varPos S (Fin.natAdd n r)).card) + m ∧
        (substMatrix S').permanent = booleanSum m (substMatrix S).permanent := by
  intro m
  induction m with
  | zero => exact fun d S => ⟨d, S, by simp, (booleanSum_zero _).symm⟩
  | succ m ih =>
    intro d S
    obtain ⟨d₁, S₁, hd₁, hperm₁, hother₁⟩ := elimLastVar (k := n + m) hhalf S
    obtain ⟨d₂, S₂, hd₂, hperm₂⟩ := ih d₁ S₁
    refine ⟨d₂, S₂, ?_, by rw [hperm₂, hperm₁, ← booleanSum_succ]⟩
    have hsum : ∑ r : Fin (m + 1), (varPos S (Fin.natAdd n r)).card =
        (∑ r : Fin m, (varPos S₁ (Fin.natAdd n r)).card) +
          (varPos S (Fin.last (n + m))).card := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hother₁ (Fin.natAdd n r), show (Fin.natAdd n r).castSucc = Fin.natAdd n r.castSucc from
        Fin.ext (by simp)]
    omega

/-- **Repeated-selector elimination for the permanent:**
over any commutative ring `K` with `2 * half = 1`, summing out `m` Boolean variables from any
projection `P` of the `d × d` generic permanent yields a projection of the
`(4 * d ^ 2 + d + m) × (4 * d ^ 2 + d + m)` generic permanent. -/
theorem isProjection_booleanSum_permanent {half : K} (hhalf : 2 * half = 1) {n m d : ℕ}
    {P : MvPolynomial (Fin (n + m)) K}
    (hP : IsProjection P (genericMatrix K d).permanent) :
    IsProjection (booleanSum m P) (genericMatrix K (4 * d ^ 2 + d + m)).permanent := by
  obtain ⟨M, hM, rfl⟩ := isProjection_permanent_iff_exists_isSubstMatrix.mp hP
  choose S hS using hM
  rw [show M = substMatrix S from Matrix.ext fun i j => (hS i j).symm]
  obtain ⟨d', S', hd', hperm'⟩ := elimAllSelectors hhalf m d S
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)))
      (fun r => varPos S (Fin.natAdd n r)) := fun r₁ _ r₂ _ hne =>
    Finset.disjoint_left.2 fun p hp₁ hp₂ => hne <| Fin.ext <| Nat.add_left_cancel <|
      congrArg Fin.val <| Sum.inl.inj <|
        ((mem_varPos_iff S _ p).1 hp₁).symm.trans ((mem_varPos_iff S _ p).1 hp₂)
  have hsum_le : ∑ r : Fin m, (varPos S (Fin.natAdd n r)).card ≤ d ^ 2 := by
    rw [← Finset.card_biUnion hdisj]
    exact (Finset.card_le_univ _).trans_eq (by simp [sq])
  have hproj := (isSubstMatrix_substMatrix S').isProjection_permanent
  rw [Fintype.card_fin] at hproj
  exact hperm' ▸ isProjection_permanent_mono (by omega) hproj

end BooleanSumElimination

end Cslib.Circuits.Arithmetic
