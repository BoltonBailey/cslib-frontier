/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# Greedy Grid Minimum Product (`gridMinProd`)

Given box side lengths `sizes : Fin n → ℕ` and a degree budget `d : ℕ`, `gridMinProd sizes d`
computes the exact minimum product `∏ i, c i` subject to `1 ≤ c i ≤ sizes i` and
`∑ i, (sizes i - c i) ≤ d` (returning `0` if some `sizes i = 0`), by greedily reducing the
smallest axes first on the sorted side-length list.

## Main definitions

* `Cslib.CombinatorialNullstellensatz.gridMinProd`: exact minimum product for a positive box size
  vector and degree budget (and `0` if some axis size is `0`).

## Main results

* `Cslib.CombinatorialNullstellensatz.gridMinProd_le_prod_and_attained`: optimality and attainment
  of `gridMinProd`.
* `Cslib.CombinatorialNullstellensatz.gridMinProd_const`: closed form of `gridMinProd` on uniform
  `q ^ n` grids (`2 ≤ q`).
-/

public section

namespace Cslib.CombinatorialNullstellensatz

open scoped BigOperators

private def sortedMinProd : List ℕ → ℕ → ℕ
  | [], _ => 1
  | s :: rest, d =>
    let take := min d (s - 1)
    (s - take) * sortedMinProd rest (d - take)

/-- Exact minimum product `min {∏ c_i | 1 ≤ c_i ≤ sizes i, ∑ (sizes i - c i) ≤ d}` when
`∀ i, 1 ≤ sizes i` (see `gridMinProd_le_prod_and_attained`); returns `0` if some `sizes i = 0`. -/
def gridMinProd {n : ℕ} (sizes : Fin n → ℕ) (d : ℕ) : ℕ :=
  sortedMinProd (((List.finRange n).map sizes).mergeSort (· ≤ ·)) d

private theorem sortedMinProd_zero (L : List ℕ) : sortedMinProd L 0 = L.prod := by
  induction L with
  | nil => rfl
  | cons s rest ih =>
    simp [sortedMinProd, ih]

private theorem two_elem_greedy_le {a b x y : ℕ} (hab : a ≤ b)
    (hx1 : 1 ≤ x) (hxa : x ≤ a) (hy1 : 1 ≤ y) (hyb : y ≤ b) :
    let B := (a - x) + (b - y)
    let u' := min B (a - 1)
    (a - u') * (b - (B - u')) ≤ x * y := by
  dsimp only
  by_cases hB : (a - x) + (b - y) ≤ a - 1
  · rw [min_eq_left hB, tsub_self, tsub_zero]
    nlinarith [show a - ((a - x) + (b - y)) + b = x + y by omega,
      show a - ((a - x) + (b - y)) ≤ x by omega, show a - ((a - x) + (b - y)) ≤ y by omega]
  · rw [min_eq_right (by omega : a - 1 ≤ (a - x) + (b - y)),
      show a - (a - 1) = 1 by omega, one_mul,
      show b - ((a - x) + (b - y) - (a - 1)) = (x - 1) + (y - 1) + 1 by omega]
    nlinarith [show x = (x - 1) + 1 by omega, show y = (y - 1) + 1 by omega]

private theorem sortedMinProd_le_mul_rest :
    ∀ (L : List ℕ) (a x d : ℕ),
      (a :: L).Pairwise (· ≤ ·) → (∀ s ∈ a :: L, 1 ≤ s) →
      1 ≤ x → x ≤ a → a - x ≤ d →
      sortedMinProd (a :: L) d ≤ x * sortedMinProd L (d - (a - x)) := by
  intro L
  induction L with
  | nil =>
    intro a x d _ _ _ hxa hdx
    simp only [sortedMinProd, mul_one]
    have hle : a - x ≤ min d (a - 1) := le_min hdx (by omega)
    exact (Nat.sub_le_sub_left hle a).trans (by omega)
  | cons b rest ih =>
    intro a x d hpw hpos hx1 hxa hdx
    have hab : a ≤ b := (List.pairwise_cons.mp hpw).1 b (by simp)
    have hpw_b : (b :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
    have hpos_b : ∀ s ∈ b :: rest, 1 ≤ s := fun s hs => hpos s (by simp [hs])
    have hb1 : 1 ≤ b := hpos_b b (by simp)
    set t₂ := min (d - (a - x)) (b - 1)
    set d₃ := d - (a - x) - t₂
    set B := (a - x) + t₂
    set u' := min B (a - 1)
    set v' := B - u'
    have h2 := two_elem_greedy_le hab hx1 hxa (by omega : 1 ≤ b - t₂) (Nat.sub_le b t₂)
    simp only [show b - (b - t₂) = t₂ by omega] at h2
    change sortedMinProd (a :: b :: rest) d ≤ x * ((b - t₂) * sortedMinProd rest d₃)
    rw [← mul_assoc]
    by_cases hB : a - 1 ≤ B
    · have hu' : u' = a - 1 := min_eq_right hB
      have ha1 : a - (a - 1) = 1 := by omega
      have hstep := ih b (b - v') (v' + d₃) hpw_b hpos_b (by omega) (Nat.sub_le _ _) (by omega)
      rw [show v' + d₃ - (b - (b - v')) = d₃ by omega] at hstep
      have h2' : b - v' ≤ x * (b - t₂) := by
        have h2a : (a - u') * (b - v') ≤ x * (b - t₂) := h2
        rwa [hu', ha1, one_mul] at h2a
      calc sortedMinProd (a :: b :: rest) d
          = sortedMinProd (b :: rest) (v' + d₃) := by
              dsimp only [sortedMinProd]
              rw [min_eq_right (by omega : a - 1 ≤ d), ha1, one_mul,
                show d - (a - 1) = v' + d₃ by omega]
        _ ≤ (b - v') * sortedMinProd rest d₃ := hstep
        _ ≤ (x * (b - t₂)) * sortedMinProd rest d₃ := Nat.mul_le_mul_right _ h2'
    · have hu' : u' = d := by
        dsimp only [u']
        rw [show B = d by omega]
        exact min_eq_left (by omega)
      calc sortedMinProd (a :: b :: rest) d
          = (a - d) * sortedMinProd (b :: rest) 0 := by
              dsimp only [sortedMinProd]
              rw [min_eq_left (by omega : d ≤ a - 1), tsub_self]
        _ = (a - u') * (b - v') * sortedMinProd rest 0 := by
              rw [hu', show v' = 0 by omega, tsub_zero, sortedMinProd_zero, sortedMinProd_zero,
                List.prod_cons, mul_assoc]
        _ ≤ (x * (b - t₂)) * sortedMinProd rest d₃ := by
              rw [show d₃ = 0 by omega]
              exact Nat.mul_le_mul_right _ h2

private theorem sortedMinProd_list_opt_and_attained :
    ∀ (L : List ℕ), L.Pairwise (· ≤ ·) → (∀ s ∈ L, 1 ≤ s) → ∀ d : ℕ,
      (∀ (c : List ℕ) (hc : c.length = L.length),
        (∀ k (hk : k < L.length), 1 ≤ c[k]'(hc.symm ▸ hk) ∧ c[k]'(hc.symm ▸ hk) ≤ L[k]) →
        (List.zipWith (· - ·) L c).sum ≤ d →
        sortedMinProd L d ≤ c.prod) ∧
      ∃ (c : List ℕ) (hc : c.length = L.length),
        (∀ k (hk : k < L.length), 1 ≤ c[k]'(hc.symm ▸ hk) ∧ c[k]'(hc.symm ▸ hk) ≤ L[k]) ∧
        (List.zipWith (· - ·) L c).sum ≤ d ∧ c.prod = sortedMinProd L d := by
  intro L
  induction L with
  | nil =>
    intro _ _ d
    refine ⟨fun c hc _ _ => ?_, ⟨[], rfl, fun k hk => absurd hk (Nat.not_lt_zero _), by simp, rfl⟩⟩
    cases c with
    | nil => simp [sortedMinProd]
    | cons _ _ => simp at hc
  | cons a rest ih =>
    intro hpw hpos d
    have hpw_r : rest.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
    have hpos_r : ∀ s ∈ rest, 1 ≤ s := fun s hs => hpos s (by simp [hs])
    have ha1 : 1 ≤ a := hpos a (by simp)
    refine ⟨?_, ?_⟩
    · intro c hc hbd hsum
      cases c with
      | nil => simp at hc
      | cons x cRest =>
        have hc' : cRest.length = rest.length := by simpa using hc
        have hx := hbd 0 (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero] at hx
        have hsum' : (a - x) + (List.zipWith (· - ·) rest cRest).sum ≤ d := by
          simpa [List.zipWith_cons_cons, List.sum_cons] using hsum
        have hih := (ih hpw_r hpos_r (d - (a - x))).1 cRest hc'
          (fun k hk => by simpa using hbd (k + 1) (Nat.succ_lt_succ hk)) (by omega)
        calc sortedMinProd (a :: rest) d
            ≤ x * sortedMinProd rest (d - (a - x)) :=
              sortedMinProd_le_mul_rest rest a x d hpw hpos hx.1 hx.2 (by omega)
          _ ≤ x * cRest.prod := Nat.mul_le_mul_left x hih
          _ = (x :: cRest).prod := rfl
    · set take := min d (a - 1)
      obtain ⟨cRest, hlen, hbd_r, hsum_r, hprod_r⟩ := (ih hpw_r hpos_r (d - take)).2
      refine ⟨(a - take) :: cRest, by simp [hlen], ?_, ?_, ?_⟩
      · intro k hk
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero]
          omega
        | succ k' => simpa using hbd_r k' (Nat.lt_of_succ_lt_succ hk)
      · simp only [List.zipWith_cons_cons, List.sum_cons]
        have : a - (a - take) = take := by omega
        omega
      · simp only [List.prod_cons, sortedMinProd, take, hprod_r]

private theorem mergeSort_finRange_eq_sort {n : ℕ} (sizes : Fin n → ℕ) :
    ((List.finRange n).map sizes).mergeSort (· ≤ ·) =
      List.ofFn (sizes ∘ Tuple.sort sizes) := by
  let σ := Tuple.sort sizes
  have hperm_fin : ((List.finRange n).map σ).Perm (List.finRange n) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective)
      (List.nodup_finRange n)).2 fun i => ?_
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨σ.symm i, σ.apply_symm_apply i⟩
  have hperm : (((List.finRange n).map sizes).mergeSort (· ≤ ·)).Perm (List.ofFn (sizes ∘ σ)) := by
    rw [List.ofFn_eq_map, ← List.map_map]
    exact (List.mergeSort_perm _ _).trans (hperm_fin.symm.map sizes)
  have hpw : (List.ofFn (sizes ∘ σ)).Pairwise (· ≤ ·) :=
    List.pairwise_ofFn.2 fun _ _ hlt => Tuple.monotone_sort sizes (le_of_lt hlt)
  exact hperm.eq_of_pairwise' (List.pairwise_mergeSort' (r := (· ≤ ·)) _) hpw

/-- Optimality and attainment of `gridMinProd sizes d`. -/
theorem gridMinProd_le_prod_and_attained {n : ℕ} (sizes : Fin n → ℕ)
    (hpos : ∀ i, 1 ≤ sizes i) (d : ℕ) :
    (∀ c : Fin n → ℕ, (∀ i, 1 ≤ c i ∧ c i ≤ sizes i) →
      (∑ i, (sizes i - c i)) ≤ d → gridMinProd sizes d ≤ ∏ i, c i) ∧
    ∃ c : Fin n → ℕ, (∀ i, 1 ≤ c i ∧ c i ≤ sizes i) ∧
      (∑ i, (sizes i - c i)) ≤ d ∧ ∏ i, c i = gridMinProd sizes d := by
  let σ := Tuple.sort sizes
  have hL : ((List.finRange n).map sizes).mergeSort (· ≤ ·) = List.ofFn (sizes ∘ σ) :=
    mergeSort_finRange_eq_sort sizes
  have hpw : (List.ofFn (sizes ∘ σ)).Pairwise (· ≤ ·) :=
    List.pairwise_ofFn.2 fun _ _ hlt => Tuple.monotone_sort sizes (le_of_lt hlt)
  have hposL : ∀ s ∈ List.ofFn (sizes ∘ σ), 1 ≤ s := by
    intro s hs
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hs
    exact hpos (σ i)
  obtain ⟨hopt, cL, hlen_c, hbd_c, hsum_c, hprod_c⟩ :=
    sortedMinProd_list_opt_and_attained (List.ofFn (sizes ∘ σ)) hpw hposL d
  have hzip_ofFn : ∀ f : Fin n → ℕ,
      List.zipWith (· - ·) (List.ofFn (sizes ∘ σ)) (List.ofFn (f ∘ σ)) =
        List.ofFn (fun i => sizes (σ i) - f (σ i)) := fun f =>
    List.ext_getElem (by simp) fun k hk1 _ => by simp
  refine ⟨?_, ?_⟩
  · intro c hbd hsum
    rw [gridMinProd, hL, ← Equiv.prod_comp σ c, ← List.prod_ofFn]
    refine hopt (List.ofFn (c ∘ σ)) (by simp) (fun k hk => by
      simpa using hbd (σ ⟨k, by simpa using hk⟩)) ?_
    rw [hzip_ofFn, List.sum_ofFn, Equiv.sum_comp σ (fun i => sizes i - c i)]
    exact hsum
  · let c : Fin n → ℕ := fun i => cL[(σ.symm i).val]'(by simp [hlen_c])
    have hcL : cL = List.ofFn (fun i => c (σ i)) :=
      List.ext_getElem (by simpa using hlen_c) fun k hk1 _ => by simp [c]
    refine ⟨c, fun i => ?_, ?_, ?_⟩
    · have hk : (σ.symm i).val < (List.ofFn (sizes ∘ σ)).length := by simp
      simpa [c] using hbd_c (σ.symm i).val hk
    · rw [← Equiv.sum_comp σ (fun i => sizes i - c i), ← List.sum_ofFn, ← hzip_ofFn]
      simpa only [Function.comp_def, ← hcL] using hsum_c
    · rw [gridMinProd, hL, ← Equiv.prod_comp σ c, ← List.prod_ofFn, ← hcL]
      exact hprod_c

private theorem sortedMinProd_replicate (q : ℕ) (hq : 2 ≤ q) :
    ∀ n d : ℕ, sortedMinProd (List.replicate n q) d =
      if d < n * (q - 1) then (q - d % (q - 1)) * q ^ (n - 1 - d / (q - 1)) else 1 := by
  intro n
  induction n with
  | zero =>
    intro d
    simp [sortedMinProd]
  | succ n ih =>
    intro d
    rw [List.replicate_succ, sortedMinProd]
    dsimp only
    have hq1 : 0 < q - 1 := by omega
    by_cases hlt : d < q - 1
    · have hlt_all : d < (n + 1) * (q - 1) := by nlinarith
      rw [min_eq_left (Nat.le_of_lt hlt), tsub_self, sortedMinProd_zero, List.prod_replicate,
        ite_eq_left hlt_all, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, Nat.add_sub_cancel,
        tsub_zero]
    · have hge : q - 1 ≤ d := by omega
      rw [min_eq_right hge, show q - (q - 1) = 1 by omega, one_mul, ih (d - (q - 1))]
      have hiff : d - (q - 1) < n * (q - 1) ↔ d < (n + 1) * (q - 1) := by
        rw [Nat.add_mul, one_mul]
        omega
      by_cases h1 : d - (q - 1) < n * (q - 1)
      · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1), ← Nat.mod_eq_sub_mod hge,
          Nat.div_eq_sub_div hq1 hge]
        congr 2
        omega
      · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]

/-- Closed form of `gridMinProd` on uniform `q ^ n` grids (`2 ≤ q`). -/
theorem gridMinProd_const {n q : ℕ} (hq : 2 ≤ q) (d : ℕ) :
    gridMinProd (fun _ : Fin n => q) d =
      if d < n * (q - 1) then (q - d % (q - 1)) * q ^ (n - 1 - d / (q - 1)) else 1 := by
  unfold gridMinProd
  have hmap : (List.finRange n).map (fun _ : Fin n => q) = List.replicate n q :=
    List.ext_getElem (by simp) fun k hk1 hk2 => by simp
  rw [hmap, List.mergeSort_eq_self (r := (· ≤ ·)) (List.pairwise_replicate.2 (Or.inr le_rfl))]
  exact sortedMinProd_replicate q hq n d

end Cslib.CombinatorialNullstellensatz
