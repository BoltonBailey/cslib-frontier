/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Combinatorics/)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.Permanent
import CslibFrontier.Foundations.Combinatorics.Bregman
import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks

/-!
# Soules's upper bound for the permanent of a nonnegative matrix

For an `n × n` matrix `A` with nonnegative real entries, write `a^*(i, 0) ≥ a^*(i, 1) ≥ ⋯ ≥
a^*(i, n - 1) ≥ 0` for the entries of row `i` sorted in nonincreasing order
(`A i (Tuple.sortDesc (A i) j)`). Let `δ_1 = 1` and
`δ_k = (k!) ^ (1 / k) - ((k - 1)!) ^ (1 / (k - 1))` for `k ≥ 2`
(`Cslib.ForMathlib.Matrix.soulesDelta`).
Soules's extension of Brégman's theorem [Soules2000] bounds the permanent by

`A.permanent ≤ ∏ i, ∑ j, a^*(i, j) * δ_{j + 1}`.

The proof decomposes each row `i` as a nonnegative linear combination of nested 0/1 prefix vectors
indexed by the decreasing sort order, expands the permanent by row multilinearity, applies
Brégman's theorem (`Matrix.permanent_le_prod_factorial_rpow`) to each resulting 0/1 matrix, factors
the resulting sum of products back into a product of row sums, and telescopes the row weights via
`∑_{l ≤ k} δ_{l + 1} = ((k + 1)!) ^ (1 / (k + 1))`.

When every entry of `A` lies in `{0, 1}` and row `i` has `r_i > 0` ones, the `i`-th row factor
equals `(r_i!) ^ (1 / r_i)`, recovering Brégman's bound [Bregman1973]; for a zero row it gives `0`.

## Main definitions

* `Cslib.ForMathlib.Matrix.soulesDelta`: the Brégman weight increments
  `δ_k = (k!) ^ (1 / k) - ((k - 1)!) ^ (1 / (k - 1))` (with `δ_0 = 0`, `δ_1 = 1`).

## Main results

* `Cslib.ForMathlib.Matrix.permanent_le_prod_sum_sortDesc_mul_soulesDelta`: Soules's upper bound on
  the permanent of a nonnegative real matrix.
* `Cslib.ForMathlib.Matrix.sum_sortDesc_mul_soulesDelta_of_zero_or_one`: on a 0/1 row with `r`
  ones, the Soules row factor equals `(r!) ^ (1 / r)` when `r > 0` and `0` when `r = 0`.

## References

* [G. W. Soules, *Extending the Minc–Bregman upper bound for the permanent*][Soules2000]
* [L. M. Brégman, *Some properties of nonnegative matrices and their permanents*][Bregman1973]
-/

public section

open Finset Matrix

namespace Cslib.ForMathlib.Matrix

/-- The increments of the Brégman row-weight sequence: `δ_0 = 0`, `δ_1 = 1`, and
`δ_k = (k!) ^ (1 / k) - ((k - 1)!) ^ (1 / (k - 1))` for `k ≥ 2`. -/
@[expose] noncomputable def soulesDelta : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 =>
    (((k + 2).factorial : ℝ) ^ (1 / ((k + 2 : ℕ) : ℝ))) -
      (((k + 1).factorial : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)))

/-- Partial sums of `soulesDelta`: `∑ l ∈ range m, soulesDelta (l + 1)` equals
`(m!) ^ (1 / m)` for `m ≥ 1` and `0` for `m = 0`. -/
private theorem sum_range_soulesDelta (m : ℕ) :
    ∑ l ∈ Finset.range m, soulesDelta (l + 1) =
      if m = 0 then 0 else (m.factorial : ℝ) ^ (1 / (m : ℝ)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    cases k with
    | zero => simp [soulesDelta]
    | succ j => simp only [Nat.succ_ne_zero, ↓reduceIte, soulesDelta]; ring

/-- Reindex a prefix sum over `Fin n` to `Finset.range r`. -/
private theorem sum_ite_val_lt {n r : ℕ} (hr : r ≤ n) (f : ℕ → ℝ) :
    ∑ j : Fin n, (if j.val < r then f j.val else 0) = ∑ m ∈ Finset.range r, f m := by
  rw [Fin.sum_univ_eq_sum_range (fun m => if m < r then f m else 0), ← Finset.sum_filter]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Partial sums over `Iic k` in `Fin n` telescope to `((k + 1)!) ^ (1 / (k + 1))`. -/
private theorem sum_Iic_soulesDelta {n : ℕ} (k : Fin n) :
    ∑ l ∈ Finset.Iic k, soulesDelta (l.val + 1) =
      ((k.val + 1).factorial : ℝ) ^ (1 / ((k.val + 1 : ℕ) : ℝ)) := by
  rw [← Finset.filter_ge_eq_Iic, Finset.sum_filter]
  simpa only [Fin.le_def, ← Nat.lt_succ_iff] using
    (sum_ite_val_lt k.isLt fun m => soulesDelta (m + 1)).trans (by simp [sum_range_soulesDelta])

/-- Row multilinearity of the permanent: if each row `i` of `A` is a linear combination
`∑ k, c i k * B i k`, then `A.permanent` expands over all row-index choices `f`. -/
private theorem permanent_eq_sum_prod_mul_permanent {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (c : Fin n → Fin n → ℝ) (B : Fin n → Fin n → Fin n → ℝ)
    (hA : ∀ i j, A i j = ∑ k, c i k * B i k j) :
    A.permanent =
      ∑ f : Fin n → Fin n, (∏ i, c i (f i)) * (Matrix.of fun i j => B i (f i) j).permanent := by
  rw [← permanent_transpose, permanent]
  simp_rw [transpose_apply, hA, Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_sum, ← permanent_transpose, permanent]
  rfl

/-- Backward telescoping sum for a tuple `a : Fin n → ℝ`: the tail differences sum to `a r`. -/
private theorem sum_Ici_tailDiff {n : ℕ} (a : Fin n → ℝ) (r : Fin n) :
    ∑ k ∈ Finset.Ici r, (a k - if h : k.val + 1 < n then a ⟨k.val + 1, h⟩ else 0) = a r := by
  cases n with
  | zero => exact r.elim0
  | succ m =>
    induction r using Fin.reverseInduction with
    | last =>
      rw [← Fin.top_eq_last, Finset.Ici_top]
      simp [Fin.top_eq_last]
    | cast i ih =>
      have hsplit : Finset.Ici i.castSucc = insert i.castSucc (Finset.Ici i.succ) := by
        ext k
        simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff,
          Fin.val_castSucc, Fin.val_succ]
        omega
      rw [hsplit, Finset.sum_insert (by simp [Fin.le_def]), ih]
      simp only [show i.castSucc.val + 1 < m + 1 from i.succ.isLt, ↓reduceDIte]
      exact sub_add_cancel (a i.castSucc) (a i.succ)

/-- **Soules's upper bound for the permanent** [Soules2000]: for any `n × n` matrix `A` with
nonnegative real entries,

`A.permanent ≤ ∏ i, ∑ j, A i (Tuple.sortDesc (A i) j) * soulesDelta (j + 1)`,

where `Tuple.sortDesc (A i)` sorts the entries of row `i` in nonincreasing order. -/
theorem permanent_le_prod_sum_sortDesc_mul_soulesDelta {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    A.permanent ≤
      ∏ i : Fin n, ∑ j : Fin n, A i (Tuple.sortDesc (A i) j) * soulesDelta (j.val + 1) := by
  let π : Fin n → Equiv.Perm (Fin n) := fun i => Tuple.sortDesc (A i)
  let a : Fin n → Fin n → ℝ := fun i k => A i (π i k)
  let c : Fin n → Fin n → ℝ := fun i k =>
    a i k - if h : k.val + 1 < n then a i ⟨k.val + 1, h⟩ else 0
  let V : Fin n → Fin n → Fin n → ℕ := fun i k j => if (π i).symm j ≤ k then 1 else 0
  have hc_nonneg (i k : Fin n) : 0 ≤ c i k := by
    dsimp only [c]
    split_ifs with h
    · exact sub_nonneg.2 (Tuple.antitone_sortDesc (A i) (Fin.mk_le_mk.2 (Nat.le_succ k.val)))
    · simpa only [sub_zero] using hA i (π i k)
  have hdecomp (i j : Fin n) : A i j = ∑ k : Fin n, c i k * (V i k j : ℝ) := by
    set r : Fin n := (π i).symm j
    rw [show A i j = a i r by simp only [a, r, Equiv.apply_symm_apply],
      ← sum_Ici_tailDiff (a i) r, ← Finset.filter_le_eq_Ici, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : r ≤ k <;> simp [c, V, r, h]
  have hV_row (i k : Fin n) : ∑ j : Fin n, V i k j = k.val + 1 := by
    rw [Fintype.sum_equiv (π i).symm _ (fun m => if m ≤ k then 1 else 0) fun _ => rfl,
      ← Finset.card_filter, Finset.filter_ge_eq_Iic, Fin.card_Iic]
  calc A.permanent
      = ∑ f : Fin n → Fin n,
          (∏ i, c i (f i)) * ((Matrix.of fun i j => V i (f i) j).permanent : ℝ) := by
        rw [permanent_eq_sum_prod_mul_permanent c (fun i k j => (V i k j : ℝ)) hdecomp]
        refine Finset.sum_congr rfl fun f _ => congrArg _ ?_
        exact ((Nat.castRingHom ℝ).map_permanent (Matrix.of fun i j => V i (f i) j)).symm
    _ ≤ ∑ f : Fin n → Fin n,
          (∏ i, c i (f i)) *
            ∏ i, (((f i).val + 1).factorial : ℝ) ^ (1 / (((f i).val + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun f _ =>
          mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => hc_nonneg i (f i))
        have hle : ∀ i j, (Matrix.of fun i j => V i (f i) j) i j ≤ 1 := fun i j => by
          dsimp only [Matrix.of_apply, V]
          split_ifs <;> omega
        simpa only [of_apply, hV_row] using permanent_le_prod_factorial_rpow hle
    _ = ∏ i : Fin n, ∑ k : Fin n,
          c i k * ((k.val + 1).factorial : ℝ) ^ (1 / ((k.val + 1 : ℕ) : ℝ)) := by
        simp_rw [← Finset.prod_mul_distrib, Fintype.prod_sum]
    _ = ∏ i : Fin n, ∑ l : Fin n, a i l * soulesDelta (l.val + 1) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp_rw [← sum_Iic_soulesDelta, Finset.mul_sum, ← Finset.filter_ge_eq_Iic,
          Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_filter, Finset.filter_le_eq_Ici, ← Finset.sum_mul, sum_Ici_tailDiff]

/-- On a 0/1 row `v : Fin n → ℝ` with `r = #{j | v j = 1}` ones, the Soules row factor equals
`(r!) ^ (1 / r)` when `r > 0` and `0` when `r = 0`, recovering Brégman's bound [Bregman1973] on
0/1 matrices. -/
theorem sum_sortDesc_mul_soulesDelta_of_zero_or_one {n : ℕ} {v : Fin n → ℝ}
    (hv : ∀ j, v j = 0 ∨ v j = 1) :
    ∑ j : Fin n, v (Tuple.sortDesc v j) * soulesDelta (j.val + 1) =
      if #{j | v j = 1} = 0 then 0
      else ((#{j | v j = 1}).factorial : ℝ) ^ (1 / ((#{j | v j = 1} : ℕ) : ℝ)) := by
  set r := #{j | v j = 1} with hr_def
  have hge (x : Fin n) : (1 : ℝ) ≤ v x ↔ v x = 1 := by
    rcases hv x with h | h <;> simp [h]
  have hcard : #{i : Fin n | (1 : ℝ) ≤ (v ∘ Tuple.sortDesc v) i} = r := by
    simp only [Function.comp_apply, hge, hr_def, Finset.card_filter]
    exact Fintype.sum_equiv (Tuple.sortDesc v) _ _ fun _ => rfl
  have hval (j : Fin n) : v (Tuple.sortDesc v j) = if j.val < r then 1 else 0 := by
    have hlt := Tuple.lt_card_ge_iff_apply_ge_of_antitone (a := (1 : ℝ)) (j := j)
      (Tuple.antitone_sortDesc v)
    rw [hcard, Function.comp_apply, hge] at hlt
    rcases hv (Tuple.sortDesc v j) with h | h <;> simp [h, hlt]
  have hr_le : r ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  rw [← sum_range_soulesDelta, ← sum_ite_val_lt hr_le fun m => soulesDelta (m + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hval j]
  split_ifs <;> ring

end Cslib.ForMathlib.Matrix
