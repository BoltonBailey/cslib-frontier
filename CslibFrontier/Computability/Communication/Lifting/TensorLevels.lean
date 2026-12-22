/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.LevelCount
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic

/-!
# Tensor powers of level witnesses

This is a step in the alternating-tree rank argument. Given the two single-coordinate
identities, we prove that a monomial missing `a` coordinates has support only on pairs
of weights summing to `2 * K + a` in the tensor bases. The full monomial gives the identity on
the weight-`K` subspace and zero elsewhere. The proof works over any commutative semiring.

The tensor products use the library's `Tensor.piKronecker`.
-/

public section

namespace Cslib.Communication.Lifting

open Finset Cslib.Tensor

variable {H K : ℕ} {F V : Type*} [CommSemiring F]

private def slices (ι : Type*) [Fintype ι] [DecidableEq ι] (K : ℕ) :
    Finset (ι → Fin (K + 1)) :=
  {j | ∑ i, (j i).val = K}

/-- Sum of tensor products indexed by all choices of levels adding to `K`. -/
def witness (ι : Type*) [Fintype ι] [DecidableEq ι]
    (W : ℕ → Matrix V V F) (K : ℕ) :
    Matrix (ι → V) (ι → V) F :=
  ∑ j ∈ slices ι K, piKronecker fun i => W (j i).val

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : V → V → Bool} {W : ℕ → Matrix V V F}
    {L R : Matrix V V F}

private def factor (G : V → V → Bool)
    (W : ℕ → Matrix V V F) (S : Finset ι) (i : ι) (j : ℕ) :=
  if i ∈ S then Matrix.of fun a b => if G a b then W j a b else 0 else W j

variable [Fintype V]

private theorem witness_apply (K : ℕ) (S : Finset ι) (x y : ι → V) :
    (piKronecker (fun _ : ι => L) *
      (Matrix.of fun a b : ι → V =>
        witness ι W K a b * ∏ i ∈ S, (if G (a i) (b i) then (1 : F) else 0)) *
      piKronecker (fun _ : ι => R)) x y =
    ∑ j ∈ slices ι K, ∏ i, (L * factor G W S i (j i).val * R) (x i) (y i) := by
  have hm :
      (Matrix.of fun a b : ι → V =>
        witness ι W K a b * ∏ i ∈ S, (if G (a i) (b i) then (1 : F) else 0)) =
      ∑ j ∈ slices ι K, piKronecker fun i => factor G W S i (j i).val := by
    ext a b
    simp only [Matrix.of_apply, witness, Matrix.sum_apply, piKronecker_apply, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [← prod_ite_mem_eq S, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · cases hg : G (a i) (b i) <;> simp [factor, hi, hg]
    · simp [factor, hi]
  rw [hm, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [piKronecker_mul, piKronecker_mul]
  rfl

variable [DecidableEq V] (level : V → ℕ)

/-- The full monomial selects exactly the diagonal indexed by weight-`K` tuples. -/
theorem witness_full (hK : K < H)
    (hdiag : ∀ j, j < H → ∀ a b,
      (L * (Matrix.of fun s t => if G s t then W j s t else 0) * R) a b =
        if a = b ∧ level a = j then 1 else 0)
    (x y : ι → V) :
    (piKronecker (fun _ : ι => L) *
      (Matrix.of fun a b : ι → V =>
        witness ι W K a b * ∏ i, (if G (a i) (b i) then (1 : F) else 0)) *
      piKronecker (fun _ : ι => R)) x y =
        if x = y ∧ wt level x = K then 1 else 0 := by
  rw [witness_apply]
  have hs (j : ι → Fin (K + 1)) :
      (∏ i, (L * factor G W univ i (j i).val * R) (x i) (y i)) =
        if ∀ i, x i = y i ∧ level (x i) = (j i).val then 1 else 0 := by
    rw [← Fintype.prod_boole]
    refine prod_congr rfl fun i _ => ?_
    rw [factor, ite_eq_left (mem_univ i)]
    exact hdiag _ (lt_of_le_of_lt (Nat.le_of_lt_succ (j i).isLt) hK) _ _
  simp only [hs]
  split_ifs with h
  · let j : ι → Fin (K + 1) := fun i =>
      ⟨level (x i), Nat.lt_succ_of_le (h.2 ▸ single_le_sum
        (f := fun i => level (x i)) (fun _ _ => Nat.zero_le _) (mem_univ i))⟩
    have hj : j ∈ slices ι K := mem_filter.mpr ⟨mem_univ _, h.2⟩
    rw [sum_eq_single_of_mem j hj]
    · exact ite_eq_left fun i => ⟨congrFun h.1 i, rfl⟩
    · intro k _ hk
      exact ite_eq_right fun h' => hk (funext fun i => Fin.ext (h' i).2.symm)
  · refine sum_eq_zero fun j hj => ite_eq_right fun h' => h ⟨funext fun i => (h' i).1, ?_⟩
    exact (sum_congr rfl fun i _ => (h' i).2).trans (mem_filter.mp hj).2

/-- The sum of the row and column weights increases by one per omitted variable. -/
theorem witness_zero (hK : K < H)
    (hdiag : ∀ j, j < H → ∀ a b,
      (L * (Matrix.of fun s t => if G s t then W j s t else 0) * R) a b =
        if a = b ∧ level a = j then 1 else 0)
    (hstep : ∀ j, j < H → ∀ a b,
      level a + level b ≠ 2 * j + 1 → (L * W j * R) a b = 0)
    (S : Finset ι) (x y : ι → V)
    (h : wt level x + wt level y ≠ 2 * K + (Fintype.card ι - S.card)) :
    (piKronecker (fun _ : ι => L) *
      (Matrix.of fun a b : ι → V =>
        witness ι W K a b * ∏ i ∈ S, (if G (a i) (b i) then (1 : F) else 0)) *
      piKronecker (fun _ : ι => R)) x y = 0 := by
  rw [witness_apply]
  refine sum_eq_zero fun j hj => ?_
  by_contra hn
  apply h
  have hs (i : ι) : level (x i) + level (y i) =
      2 * (j i).val + if i ∈ Sᶜ then 1 else 0 := by
    have hi : (L * factor G W S i (j i).val * R) (x i) (y i) ≠ 0 :=
      fun he => hn (prod_eq_zero (mem_univ i) he)
    have hj' := lt_of_le_of_lt (Nat.le_of_lt_succ (j i).isLt) hK
    by_cases hm : i ∈ S
    · rw [factor, ite_eq_left hm, hdiag _ hj'] at hi
      obtain ⟨he, hl⟩ := of_not_not fun h' => hi (ite_eq_right h')
      rw [ite_eq_right (notMem_compl.mpr hm), ← he, hl, two_mul, add_zero]
    · rw [factor, ite_eq_right hm] at hi
      rw [ite_eq_left (mem_compl.mpr hm)]
      exact of_not_not fun h' => hi (hstep _ hj' _ _ h')
  rw [wt, wt, ← sum_add_distrib]
  simp_rw [hs]
  rw [sum_add_distrib, ← mul_sum, (mem_filter.mp hj).2, sum_ite_mem_eq]
  simp [card_compl]

end Cslib.Communication.Lifting
