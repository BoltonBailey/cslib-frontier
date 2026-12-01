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
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin

/-!
# Soules's upper bound for the permanent of a nonnegative matrix

For an `n × n` matrix `A` with nonnegative real entries, write `a^*(i, 0) ≥ a^*(i, 1) ≥ ⋯ ≥
a^*(i, n - 1) ≥ 0` for the entries of row `i` sorted in nonincreasing order
(`A i (Tuple.sortDesc (A i) j)`). Let `δ_1 = 1` and
`δ_k = (k!) ^ (1 / k) - ((k - 1)!) ^ (1 / (k - 1))` for `k ≥ 2` (`Matrix.soulesDelta`).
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

* `Matrix.soulesDelta`: the Brégman weight increments
  `δ_k = (k!) ^ (1 / k) - ((k - 1)!) ^ (1 / (k - 1))` (with `δ_0 = 0`, `δ_1 = 1`).

## Main results

* `Matrix.permanent_le_prod_sum_sortDesc_mul_soulesDelta`: Soules's upper bound on the permanent
  of a nonnegative real matrix.
* `Matrix.sum_sortDesc_mul_soulesDelta_of_zero_or_one`: on a 0/1 row with `r` ones, the Soules row
  factor equals `(r!) ^ (1 / r)` when `r > 0` and `0` when `r = 0`.

## References

* [G. W. Soules, *Extending the Minc–Bregman upper bound for the permanent*][Soules2000]
* [L. M. Brégman, *Some properties of nonnegative matrices and their permanents*][Bregman1973]
-/

public section

open Finset

namespace Matrix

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
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, soulesDelta]
      ring

/-- Partial sums over `Iic k` in `Fin n` telescope to `((k + 1)!) ^ (1 / (k + 1))`. -/
private theorem sum_Iic_soulesDelta {n : ℕ} (k : Fin n) :
    ∑ l ∈ Finset.Iic k, soulesDelta (l.val + 1) =
      ((k.val + 1).factorial : ℝ) ^ (1 / ((k.val + 1 : ℕ) : ℝ)) := by
  have hbij : ∑ l ∈ Finset.Iic k, soulesDelta (l.val + 1) =
      ∑ m ∈ Finset.range (k.val + 1), soulesDelta (m + 1) := by
    refine Finset.sum_nbij (fun l : Fin n => l.val) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro l hl
      simp only [Finset.mem_Iic, Fin.le_def] at hl
      simp only [Finset.mem_range]
      omega
    · intro l₁ _ l₂ _ h
      exact Fin.ext h
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_range] at hm
      exact ⟨⟨m, by omega⟩, by simp only [Finset.mem_coe, Finset.mem_Iic, Fin.le_def]; omega, rfl⟩
  rw [hbij, sum_range_soulesDelta]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]

/-- Row multilinearity of the permanent: if each row `i` of `A` is a linear combination
`∑ k, c i k * B i k`, then `A.permanent` expands over all row-index choices `f`. -/
private theorem permanent_eq_sum_prod_mul_permanent {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (c : Fin n → Fin n → ℝ) (B : Fin n → Fin n → Fin n → ℝ)
    (hA : ∀ i j, A i j = ∑ k, c i k * B i k j) :
    A.permanent =
      ∑ f : Fin n → Fin n, (∏ i, c i (f i)) * (Matrix.of fun i j => B i (f i) j).permanent := by
  rw [← permanent_transpose, permanent]
  have h1 : ∀ σ : Equiv.Perm (Fin n),
      ∏ i, Aᵀ (σ i) i = ∑ f : Fin n → Fin n, (∏ i, c i (f i)) * ∏ i, B i (f i) (σ i) := by
    intro σ
    calc ∏ i, Aᵀ (σ i) i
        = ∏ i, ∑ k, c i k * B i k (σ i) :=
          Finset.prod_congr rfl fun i _ => by simp only [transpose_apply, hA]
      _ = ∑ f : Fin n → Fin n, ∏ i, (c i (f i) * B i (f i) (σ i)) := Fintype.prod_sum _
      _ = ∑ f : Fin n → Fin n, (∏ i, c i (f i)) * ∏ i, B i (f i) (σ i) :=
          Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_sum, ← permanent_transpose, permanent]
  rfl

/-- Backward telescoping sum for a tuple `a : Fin n → ℝ`: the tail differences sum to `a r`. -/
private theorem sum_Ici_tailDiff {n : ℕ} (a : Fin n → ℝ) (r : Fin n) :
    ∑ k ∈ Finset.Ici r, (a k - if h : k.val + 1 < n then a ⟨k.val + 1, h⟩ else 0) = a r := by
  have haux : ∀ m (hm : m ≤ n),
      ∑ k : Fin n with n - m ≤ k.val,
        (a k - if h : k.val + 1 < n then a ⟨k.val + 1, h⟩ else 0) =
      if h : n - m < n then a ⟨n - m, h⟩ else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      have hemp : (Finset.univ.filter fun k : Fin n => n - 0 ≤ k.val) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.sum_empty]
      simp
    | succ m ih =>
      intro hm
      have hlt : n - (m + 1) < n := by omega
      let x : Fin n := ⟨n - (m + 1), hlt⟩
      have hsplit : (Finset.univ.filter fun k : Fin n => n - (m + 1) ≤ k.val) =
          insert x (Finset.univ.filter fun k : Fin n => n - m ≤ k.val) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, x]
        omega
      have hxnot : x ∉ Finset.univ.filter (fun k : Fin n => n - m ≤ k.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
        omega
      rw [hsplit, Finset.sum_insert hxnot, ih (by omega)]
      have hxeq : x.val + 1 = n - m := by simp only [x]; omega
      by_cases hnm : n - m < n
      · have h1 : x.val + 1 < n := by omega
        have hfin : (⟨x.val + 1, h1⟩ : Fin n) = ⟨n - m, hnm⟩ := Fin.ext hxeq
        simp only [h1, hnm, ↓reduceDIte, hfin, hlt]
        ring
      · have h1 : ¬ x.val + 1 < n := by omega
        simp only [h1, hnm, ↓reduceDIte, hlt, sub_zero, add_zero]
        rfl
  have hset : Finset.Ici r = Finset.univ.filter (fun k : Fin n => n - (n - r.val) ≤ k.val) := by
    ext k
    simp only [Finset.mem_Ici, Fin.le_def, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hset, haux (n - r.val) (Nat.sub_le n r.val)]
  have hlt : n - (n - r.val) < n := by omega
  have hfin : (⟨n - (n - r.val), hlt⟩ : Fin n) = r :=
    Fin.ext (show n - (n - r.val) = r.val by have := r.isLt; omega)
  simp [hlt, hfin]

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
  let V : Fin n → Fin n → Fin n → ℕ := fun i k j =>
    if ((π i).symm j).val ≤ k.val then 1 else 0
  have ha_anti : ∀ i, Antitone (a i) := fun i => Tuple.antitone_sortDesc (A i)
  have hc_nonneg : ∀ i k, 0 ≤ c i k := by
    intro i k
    dsimp only [c]
    split_ifs with h
    · exact sub_nonneg.2 (ha_anti i (Fin.mk_le_mk.2 (Nat.le_succ k.val)))
    · rw [sub_zero]; exact hA i (π i k)
  have hdecomp : ∀ i j, A i j = ∑ k : Fin n, c i k * (V i k j : ℝ) := by
    intro i j
    set r : Fin n := (π i).symm j
    have hAij : A i j = a i r := by simp only [a, r, Equiv.apply_symm_apply]
    have hsum : ∑ k : Fin n, c i k * (V i k j : ℝ) = ∑ k ∈ Finset.Ici r, c i k := by
      have hfilt : Finset.univ.filter (fun k : Fin n => r ≤ k) = Finset.Ici r := by
        ext k; simp
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [V]
      change c i k * ((if r.val ≤ k.val then 1 else 0 : ℕ) : ℝ) = if r ≤ k then c i k else 0
      by_cases h : r ≤ k
      · have hval : r.val ≤ k.val := Fin.le_def.1 h
        simp [h, hval]
      · have hval : ¬ r.val ≤ k.val := fun h' => h (Fin.le_def.2 h')
        simp [h, hval]
    rw [hAij, hsum]
    exact (sum_Ici_tailDiff (a i) r).symm
  have hV_row : ∀ i k, ∑ j : Fin n, V i k j = k.val + 1 := by
    intro i k
    have hreidx : ∑ j : Fin n, V i k j = ∑ m : Fin n, if m.val ≤ k.val then 1 else 0 := by
      refine Fintype.sum_equiv (π i).symm _ _ fun j => rfl
    rw [hreidx, ← Finset.card_filter]
    have hfilt : (Finset.univ.filter fun m : Fin n => m.val ≤ k.val) = Finset.Iic k := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
    rw [hfilt, Fin.card_Iic]
  have hV_le_one : ∀ f : Fin n → Fin n, ∀ i j, V i (f i) j ≤ 1 := by
    intro f i j
    dsimp only [V]
    split_ifs <;> omega
  calc A.permanent
      = ∑ f : Fin n → Fin n,
          (∏ i, c i (f i)) * (Matrix.of fun i j => (V i (f i) j : ℝ)).permanent :=
        permanent_eq_sum_prod_mul_permanent c (fun i k j => (V i k j : ℝ)) hdecomp
    _ = ∑ f : Fin n → Fin n,
          (∏ i, c i (f i)) * ((Matrix.of fun i j => V i (f i) j).permanent : ℝ) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        exact congrArg _
          ((Nat.castRingHom ℝ).map_permanent (Matrix.of fun i j => V i (f i) j)).symm
    _ ≤ ∑ f : Fin n → Fin n,
          (∏ i, c i (f i)) *
            ∏ i, (((f i).val + 1).factorial : ℝ) ^ (1 / (((f i).val + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun f _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => hc_nonneg i (f i))
        have hb := permanent_le_prod_factorial_rpow (A := Matrix.of fun i j => V i (f i) j)
          (hV_le_one f)
        refine hb.trans_eq (Finset.prod_congr rfl fun i _ => ?_)
        simp only [of_apply, hV_row i (f i)]
    _ = ∑ f : Fin n → Fin n,
          ∏ i, (c i (f i) *
            (((f i).val + 1).factorial : ℝ) ^ (1 / (((f i).val + 1 : ℕ) : ℝ))) := by
        refine Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib.symm
    _ = ∏ i : Fin n, ∑ k : Fin n,
          c i k * ((k.val + 1).factorial : ℝ) ^ (1 / ((k.val + 1 : ℕ) : ℝ)) :=
        (Fintype.prod_sum fun i k =>
          c i k * ((k.val + 1).factorial : ℝ) ^ (1 / ((k.val + 1 : ℕ) : ℝ))).symm
    _ = ∏ i : Fin n, ∑ l : Fin n, a i l * soulesDelta (l.val + 1) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        calc ∑ k : Fin n, c i k * ((k.val + 1).factorial : ℝ) ^ (1 / ((k.val + 1 : ℕ) : ℝ))
            = ∑ k : Fin n, c i k * ∑ l ∈ Finset.Iic k, soulesDelta (l.val + 1) :=
              Finset.sum_congr rfl fun k _ => by rw [sum_Iic_soulesDelta]
          _ = ∑ k : Fin n, ∑ l : Fin n,
                if l ≤ k then c i k * soulesDelta (l.val + 1) else 0 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum, ← Finset.sum_filter]
              have hfilt : Finset.univ.filter (fun l : Fin n => l ≤ k) = Finset.Iic k := by
                ext l; simp
              rw [hfilt]
          _ = ∑ l : Fin n, ∑ k : Fin n,
                if l ≤ k then c i k * soulesDelta (l.val + 1) else 0 := Finset.sum_comm
          _ = ∑ l : Fin n, (∑ k ∈ Finset.Ici l, c i k) * soulesDelta (l.val + 1) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_mul, ← Finset.sum_filter]
              have hfilt : Finset.univ.filter (fun k : Fin n => l ≤ k) = Finset.Ici l := by
                ext k; simp
              rw [hfilt]
          _ = ∑ l : Fin n, a i l * soulesDelta (l.val + 1) :=
              Finset.sum_congr rfl fun l _ => by rw [sum_Ici_tailDiff]

/-- On a 0/1 row `v : Fin n → ℝ` with `r = #{j | v j = 1}` ones, the Soules row factor equals
`(r!) ^ (1 / r)` when `r > 0` and `0` when `r = 0`, recovering Brégman's bound [Bregman1973] on
0/1 matrices. -/
theorem sum_sortDesc_mul_soulesDelta_of_zero_or_one {n : ℕ} {v : Fin n → ℝ}
    (hv : ∀ j, v j = 0 ∨ v j = 1) :
    ∑ j : Fin n, v (Tuple.sortDesc v j) * soulesDelta (j.val + 1) =
      if #{j | v j = 1} = 0 then 0
      else ((#{j | v j = 1}).factorial : ℝ) ^ (1 / ((#{j | v j = 1} : ℕ) : ℝ)) := by
  set r := #{j | v j = 1} with hr_def
  have hanti : Antitone (v ∘ Tuple.sortDesc v) := Tuple.antitone_sortDesc v
  have hcard_eq : #{j : Fin n | (v ∘ Tuple.sortDesc v) j = 1} = r := by
    rw [hr_def]
    refine Finset.card_nbij (fun j => Tuple.sortDesc v j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ h; exact (Tuple.sortDesc v).injective h
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨(Tuple.sortDesc v).symm j,
        by simp [Function.comp_apply, hj], Equiv.apply_symm_apply _ _⟩
  have hge_iff : ∀ j : Fin n,
      (1 : ℝ) ≤ (v ∘ Tuple.sortDesc v) j ↔ (v ∘ Tuple.sortDesc v) j = 1 := by
    intro j
    rcases hv (Tuple.sortDesc v j) with h | h <;> simp [Function.comp_apply, h]
  have hval : ∀ j : Fin n, v (Tuple.sortDesc v j) = if j.val < r then 1 else 0 := by
    intro j
    have hlt := Tuple.lt_card_ge_iff_apply_ge_of_antitone (a := (1 : ℝ)) (j := j) hanti
    have hfilt_eq : #{i : Fin n | (1 : ℝ) ≤ (v ∘ Tuple.sortDesc v) i} = r := by
      rw [← hcard_eq]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hge_iff i
    rw [hfilt_eq, hge_iff] at hlt
    rcases hv (Tuple.sortDesc v j) with h | h
    · have hnot : ¬ j.val < r := by
        intro hlt'
        have := hlt.mp hlt'
        simp only [Function.comp_apply] at this
        linarith
      simp [h, hnot]
    · have hlt' : j.val < r := hlt.mpr h
      simp [h, hlt']
  have hsum : ∑ j : Fin n, v (Tuple.sortDesc v j) * soulesDelta (j.val + 1) =
      ∑ m ∈ Finset.range r, soulesDelta (m + 1) := by
    calc ∑ j : Fin n, v (Tuple.sortDesc v j) * soulesDelta (j.val + 1)
        = ∑ j : Fin n, if j.val < r then soulesDelta (j.val + 1) else 0 :=
          Finset.sum_congr rfl fun j _ => by rw [hval j]; split_ifs <;> ring
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < r), soulesDelta (j.val + 1) :=
          (Finset.sum_filter _ _).symm
      _ = ∑ m ∈ Finset.range r, soulesDelta (m + 1) := by
          have hr_le : r ≤ n := by
            rw [hr_def]
            exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
          refine Finset.sum_nbij (fun j : Fin n => j.val) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.2 hj
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro m hm
            rw [Finset.mem_coe, Finset.mem_range] at hm
            exact ⟨⟨m, lt_of_lt_of_le hm hr_le⟩,
              by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact hm,
              rfl⟩
  rw [hsum, sum_range_soulesDelta]

end Matrix
